"""Recall: reading long-term memory by program, the way a recursive LM reads a long context.

Memory only grows, and without recall it reaches a prompt only as fixed slices --
the last eight attempts, the eight failures with the most words in common, a
substring search. Past a few hundred records the slice drops the attempt that
mattered, and the raw trail of every run (the `events` table) is never read at
all. Putting more of it in the prompt only moves the limit.

So, after Recursive Language Models (Zhang et al., github.com/alexzhang13/rlm):
memory is never pasted into a prompt. It stays in the database, and the
Recaller -- an ordinary agent of this package, with its budgets and audit log --
answers one question about it by writing Python against it:

  sql(query, *args)        read-only SQL over attempts, statement_memory,
                           events, nodes, edges, topics
  trail(attempt_id)        the tool calls of the run behind an attempt
  llm_query(prompt)        one sub-call to a model, for what code cannot judge
  llm_query_batched(ps)    the same over a list, concurrently
  fingerprint(kind, stmt)  a statement's memory key (lean/source.py)

and only the answer comes back, every claim cited by attempt id or
fingerprint. As everywhere else here the control stays deterministic: the gate
(`Memory.check`) never asks the Recaller anything, citations that do not exist
are refused mechanically, and the REPL can read the database but not write it.
"""

from __future__ import annotations

import ast
import builtins
import hashlib
import json
import re
import sqlite3
import sys
import time
import traceback
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace
from typing import Any, Callable

from ..config import Config, ModelSpec
from ..kb import Store
from ..lean.source import statement_fingerprint
from ..llm import LLM
from .base import Agent, AgentRun, Tool, ToolOutcome

# What the REPL may import: nothing that writes, opens a socket or starts a
# process. With the builtins below and the attribute check (`_escapes`) this
# keeps an accident -- or an instruction smuggled into memory text -- from
# being one line away. It is still an in-process `exec`, not an OS sandbox.
ALLOWED_IMPORTS = frozenset({
    "re", "json", "math", "collections", "itertools", "functools", "statistics",
    "datetime", "time", "difflib", "textwrap", "string", "heapq", "operator",
})

_BLOCKED_BUILTINS = {"open", "exec", "eval", "compile", "input", "breakpoint", "exit",
                     "quit", "help", "globals", "vars", "memoryview", "__import__",
                     "getattr", "setattr", "delattr"}

# The ways out of a Python namespace: dunder attributes
# (`().__class__.__base__.__subclasses__()`) and the frame and code objects
# behind generators, coroutines and tracebacks. Memory text can carry what an
# agent read in a paper, so the code a model writes over it is checked for
# these before it runs -- not a sandbox, but no known escape without them.
_BLOCKED_ATTRS = frozenset({
    "gi_frame", "gi_code", "cr_frame", "cr_code", "ag_frame", "ag_code", "f_back",
    "f_globals", "f_locals", "f_builtins", "f_code", "tb_frame", "tb_next", "mro",
})

FP_RE = re.compile(r"^[0-9a-f]{20}$")
CITE_RE = re.compile(r"#(\d+)\b")

SCHEMA_DOC = """\
Tables (SQLite; JSON columns are text -- use json_extract):
  attempts(id, ts, node_id, name, fingerprint, agent, model, kind, channel,
           outcome, failure_class, approach, error_excerpt, lemmas_wanted JSON,
           turns, elapsed, cost_usd, meta JSON)
      kind: prove | decompose | triage | retire | experiment | question | ...
      meta: stuck_at, ruled_out [..], candidate (last proof tried), events [lo, hi],
            topic, code/output (experiments), score/scores/axis/baseline (questions)
      The topic of an attempt: json_extract(meta,'$.topic'), else its node's topic.
  statement_memory(fingerprint, kind, statement, informal, topic, names JSON,
           verdict, evidence, attempts_total, retries, retry_after, updated_at)
      verdict: disproved | vacuous | ill_formed | trivial | duplicate_of |
               out_of_reach | unformalizable | false_claimed | rejected | settled
  nodes(id, name, kind, topic, status, statement, informal, proof, last_error, meta JSON)
      status: proved | stated | open | rejected | parked | ...
  edges(src, dst, kind)       src depends on dst
  topics(name, domain, title, description)
  events(id, ts, agent, node_id, kind, payload JSON)   the raw audit log; large.
      Read it through trail(attempt_id), or with a WHERE on node_id / id range.
"""

RECALL_SYSTEM = """\
You answer one question about the long-term memory of a research programme
that formalizes mathematics in Lean 4: every statement it tried, what became of
it, every recorded attempt's approach and where it got stuck, experiments and
their output, the referee's reviews of proposed questions.

The memory is NOT in this prompt. It is in a SQLite database you query from a
Python REPL, through the `python` tool. The REPL keeps its variables between
calls. Available there:

  sql(query, *args) -> list[dict]   read-only; at most {rows} rows per call
  trail(attempt_id, max_chars=6000) -> str   the tool calls behind an attempt
  llm_query(prompt) -> str          one model call, no tools, ~{sub_chars} chars max
  llm_query_batched(prompts) -> list[str]   several at once, same order
  fingerprint(kind, statement) -> str       a statement's memory key
  QUESTION, SCOPE                    the question and its hints, as variables
  print(...)                         the only way to see anything; output over
                                     {out_chars} chars is cut off

{schema}
How to work -- you are an orchestrator, not a reader:
1. Probe first: counts, the topics and kinds involved, a few rows. Never print
   a whole table.
2. Narrow with SQL (topic, kind, outcome, verdict, LIKE on a few distinctive
   words, json_extract on meta). Words are not enough: the same idea is often
   worded differently (a Lean name vs. the English, "GF(2)" vs. "ZMod 2"), so
   cast a wide net of candidates and let llm_query judge relevance.
3. For meaning -- is this the same statement, the same proof idea, does this
   failure bear on the question -- put candidates in chunks into
   llm_query_batched and ask a narrow question per chunk. Keep its answers in
   variables; combine them in code.
4. When the question is about how something failed, read the trail or the
   meta (stuck_at, ruled_out, candidate) of the attempts that matter.

Work in few, full cells: several queries and prints per `python` call, not
one. Most questions are settled in four to eight calls; the budget is hard,
and an answer not submitted when it runs out is lost.

Then call `submit_recall`:
* `answer`: what the memory says, compact and specific -- names, verdicts,
  approaches, where things got stuck, what was ruled out. Cite every claim with
  the attempt id (#123) or the statement's fingerprint. Say what the memory
  does NOT contain when that matters. No advice beyond what the records say.
* `cites`: every attempt id ("#123") and fingerprint you rely on. Each is
  checked against the database; one that does not exist is refused.
* `found`: false when nothing in memory bears on the question -- that is a
  useful answer, not a failure. Do not stretch loosely related records into one.
"""

SUB_SYSTEM = (
    "You are a careful reader helping search a research log. Answer only from the "
    "text you are given, briefly; say 'none' when nothing in it is relevant."
)


@dataclass
class Recall:
    found: bool
    answer: str
    cites: list[str] = field(default_factory=list)
    turns: int = 0
    subcalls: int = 0
    cached: bool = False

    def render(self, heading: str = "### Recalled from memory") -> str:
        if not self.found:
            return f"{heading}\nNothing in memory bears on this. {self.answer}".rstrip()
        src = ", ".join(self.cites)
        return f"{heading}\n{self.answer.strip()}\n(sources: {src})"


class Workspace:
    """The REPL: a persistent namespace over a read-only connection."""

    def __init__(
        self,
        db_path,
        *,
        query: Callable[[str], str],
        rows: int = 200,
        out_chars: int = 8000,
        cell_seconds: float = 30.0,
        subcalls: int = 24,
        sub_chars: int = 200_000,
        workers: int = 4,
        variables: dict[str, Any] | None = None,
    ):
        self.conn = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True,
                                    check_same_thread=False, timeout=30)
        self.conn.row_factory = sqlite3.Row
        self.conn.execute("PRAGMA query_only=ON")
        self._query = query
        self.rows, self.out_chars = rows, out_chars
        self.cell_seconds, self.subcalls_max, self.sub_chars = cell_seconds, subcalls, sub_chars
        self.workers = workers
        self.subcalls = 0
        self._buf: list[str] = []
        self._deadline = 0.0
        self._paused = 0.0
        safe = {k: v for k, v in vars(builtins).items() if k not in _BLOCKED_BUILTINS}
        safe["__import__"] = _safe_import
        safe["print"] = self._print
        self.ns: dict[str, Any] = {
            "__builtins__": safe,
            "__name__": "recall",
            "sql": self.sql,
            "trail": self.trail,
            "llm_query": self.llm_query,
            "llm_query_batched": self.llm_query_batched,
            "fingerprint": lambda kind, statement, body="": statement_fingerprint(
                kind, statement, body),
            **(variables or {}),
        }

    def close(self) -> None:
        try:
            self.conn.close()
        except Exception:
            pass

    # ----------------------------------------------------------- REPL functions
    def _print(self, *args, sep=" ", end="\n", **_):
        self._buf.append(sep.join(str(a) for a in args) + end)

    def sql(self, query: str, *args) -> list[dict[str, Any]]:
        if len(args) == 1 and isinstance(args[0], (list, tuple)):
            args = tuple(args[0])
        cur = self.conn.execute(query, args)
        got = cur.fetchmany(self.rows + 1)
        if len(got) > self.rows:
            self._print(f"[sql: more than {self.rows} rows; kept the first {self.rows} -- "
                        f"narrow the WHERE, or COUNT first]")
            got = got[: self.rows]
        return [dict(r) for r in got]

    def trail(self, attempt_id: int, max_chars: int = 6000) -> str:
        r = self.conn.execute("SELECT meta, node_id FROM attempts WHERE id=?",
                              (int(attempt_id),)).fetchone()
        if r is None:
            return f"(no attempt #{attempt_id})"
        ev = (json.loads(r["meta"] or "{}") or {}).get("events") or []
        if len(ev) != 2 or not ev[0]:
            return f"(attempt #{attempt_id} has no recorded trail)"
        lines, size = [], 0
        for e in self.conn.execute(
            "SELECT id, agent, kind, payload FROM events WHERE id BETWEEN ? AND ?"
            " AND kind IN ('tool_call', 'tool_error') ORDER BY id", (int(ev[0]), int(ev[1]))
        ):
            p = json.loads(e["payload"] or "{}")
            line = (f"e{e['id']} {e['agent']} {p.get('tool', e['kind'])}: "
                    f"{json.dumps(p.get('input', ''), ensure_ascii=False)[:600]}\n"
                    f"   -> {str(p.get('output') or p.get('error') or '')[:900]}")
            lines.append(line)
            size += len(line)
            if size > max_chars:
                lines.append("…[trail cut off; slice it with sql on events]")
                break
        return "\n".join(lines) or f"(attempt #{attempt_id}: no tool calls in its trail)"

    def _reserve(self, n: int) -> None:
        if self.subcalls + n > self.subcalls_max:
            raise RuntimeError(
                f"sub-call budget: {self.subcalls} of {self.subcalls_max} used, {n} more "
                f"asked for. Put more candidates in each prompt, or submit what you have.")
        self.subcalls += n

    def _one(self, prompt: str) -> str:
        if len(prompt) > self.sub_chars:
            raise ValueError(f"prompt of {len(prompt)} chars; the limit is {self.sub_chars} "
                             f"-- split it into chunks")
        return self._query(prompt)

    def llm_query(self, prompt: str) -> str:
        self._reserve(1)
        t0 = time.monotonic()
        try:
            return self._one(str(prompt))
        finally:
            self._paused += time.monotonic() - t0

    def llm_query_batched(self, prompts) -> list[str]:
        prompts = [str(p) for p in prompts]
        self._reserve(len(prompts))
        t0 = time.monotonic()
        try:
            with ThreadPoolExecutor(max_workers=max(1, min(self.workers, len(prompts)))) as ex:
                futs = [ex.submit(self._one, p) for p in prompts]
            out = []
            for f in futs:
                try:
                    out.append(f.result())
                except Exception as e:
                    out.append(f"[error: {e}]")
            return out
        finally:
            self._paused += time.monotonic() - t0

    # --------------------------------------------------------------- running
    def _over(self) -> bool:
        return time.monotonic() - self._paused > self._deadline

    def _tracer(self, frame, event, arg):
        # A runaway loop must not hang the daily run: the cell's own time
        # (sub-calls excluded) is checked on every line *it* executes. Library
        # frames -- the model client inside llm_query -- are not traced.
        if frame.f_code.co_filename != "<recall>":
            return None
        if event == "line" and self._over():
            raise TimeoutError(f"cell ran past {self.cell_seconds:.0f}s")
        return self._tracer

    def _progress(self) -> int:
        return 1 if self._over() else 0  # nonzero interrupts the SQL statement

    def run(self, code: str) -> str:
        self._buf = []
        try:
            tree = ast.parse(code, mode="exec")
        except SyntaxError as e:
            return f"SyntaxError: {e}"
        bad = _escapes(tree)
        if bad:
            return (f"Refused before running: {', '.join(bad)}. Attributes starting with "
                    f"'_' and frame/code attributes are not available here.")
        last = None
        if tree.body and isinstance(tree.body[-1], ast.Expr):
            last = ast.Expression(tree.body.pop().value)
        self._paused = 0.0
        self._deadline = time.monotonic() + self.cell_seconds
        prev = sys.gettrace()
        self.conn.set_progress_handler(self._progress, 10000)
        sys.settrace(self._tracer)
        try:
            exec(compile(tree, "<recall>", "exec"), self.ns)
            if last is not None:
                val = eval(compile(last, "<recall>", "eval"), self.ns)
                if val is not None:
                    self._print(repr(val))
        except (Exception, SystemExit) as e:
            tb = traceback.extract_tb(e.__traceback__)
            where = next((f"line {f.lineno}: " for f in reversed(tb)
                          if f.filename == "<recall>"), "")
            if isinstance(e, sqlite3.OperationalError) and "interrupted" in str(e):
                e = TimeoutError(f"SQL ran past {self.cell_seconds:.0f}s")
            self._print(f"{type(e).__name__}: {where}{e}")
        finally:
            sys.settrace(prev)
            self.conn.set_progress_handler(None, 0)
        out = "".join(self._buf)
        if len(out) > self.out_chars:
            out = (out[: self.out_chars]
                   + f"\n…[output cut at {self.out_chars} of {len(out)} chars: print less, "
                   f"or hand the variable to llm_query]")
        return out or "(no output -- print what you want to see)"


def _escapes(tree: ast.AST) -> list[str]:
    bad = []
    for n in ast.walk(tree):
        if isinstance(n, ast.Attribute) and (n.attr.startswith("_") or n.attr in _BLOCKED_ATTRS):
            bad.append(f".{n.attr} (line {n.lineno})")
        elif isinstance(n, ast.Name) and n.id.startswith("__"):
            bad.append(f"{n.id} (line {n.lineno})")
    return list(dict.fromkeys(bad))


def _safe_import(name, globals=None, locals=None, fromlist=(), level=0):
    if level or name.split(".")[0] not in ALLOWED_IMPORTS:
        raise ImportError(f"import of {name!r} is not available here "
                          f"(allowed: {', '.join(sorted(ALLOWED_IMPORTS))})")
    return builtins.__import__(name, globals, locals, fromlist, level)


class Recaller(Agent):
    """One question about memory, answered by code over it."""

    name = "recall"

    def __init__(self, cfg: Config, spec: ModelSpec, llm: LLM, store: Store,
                 ws: Workspace, log=None):
        super().__init__(cfg, spec, llm, store, log)
        self.ws = ws
        # An answer given in the debrief call, after the budget ran out: what
        # the reading found is kept rather than discarded with the run.
        self.late: Recall | None = None

    def system_prompt(self) -> str:
        return RECALL_SYSTEM.format(rows=self.ws.rows, sub_chars=self.ws.sub_chars,
                                    out_chars=self.ws.out_chars, schema=SCHEMA_DOC)

    def debrief_tool(self) -> Tool:
        def late(a: dict) -> ToolOutcome:
            out = self._submit(a)
            if out.done:
                self.late = out.result
            return out

        # Its own name: the base loop offers the debrief only when that tool
        # has not been called, and a refused `submit_recall` must not use it up.
        submit = self._submit_tool()
        return Tool("submit_recall_now", submit.description, submit.schema, late)

    def debrief_note(self, tool_name: str) -> str:
        return (f"[budget] The turn budget is spent. Call {tool_name} now with what "
                f"you have found so far -- cite only records you actually read, and "
                f"say in the answer what you did not get to.")

    def _submit_tool(self) -> Tool:
        return Tool(
            "submit_recall",
            "Submit the answer, with every attempt id (#123) and fingerprint it "
            "relies on. Refused if a citation does not exist.",
            {
                "type": "object",
                "properties": {
                    "found": {"type": "boolean"},
                    "answer": {"type": "string"},
                    "cites": {"type": "array", "items": {"type": "string"}},
                },
                "required": ["found", "answer", "cites"],
            },
            self._submit,
        )

    def tools(self) -> list[Tool]:
        return [
            Tool(
                "python",
                "Run Python in the memory REPL (variables persist between calls). "
                "Only what you print is shown; a bare expression on the last line is "
                "printed too.",
                {"type": "object", "properties": {"code": {"type": "string"}},
                 "required": ["code"]},
                lambda a: ToolOutcome(self.ws.run(a.get("code", ""))),
            ),
            self._submit_tool(),
        ]

    def _submit(self, a: dict) -> ToolOutcome:
        found = bool(a.get("found"))
        answer = (a.get("answer") or "").strip()
        limit = self.cfg.memory_recall_answer_chars
        if len(answer) > limit:
            return ToolOutcome(f"Refused: the answer is {len(answer)} chars, the limit is "
                               f"{limit} -- cut at least {len(answer) - limit}. Keep what "
                               f"bears on the question; the cites list does not count.",
                               is_error=True)
        cites = [str(c).strip() for c in a.get("cites") or [] if str(c).strip()]
        cites += [f"#{n}" for n in CITE_RE.findall(answer)]
        cites = list(dict.fromkeys(normalize_cite(c) for c in cites))
        bad = [c for c in cites if not self._exists(c)]
        if bad:
            events = [c for c in bad if self._is_event(c)]
            note = (f" {', '.join(events)} {'is an event id' if len(events) == 1 else 'are event ids'}"
                    f", not attempts: cite the attempt the event belongs to, or write "
                    f"'event 123' without the #." if events else "")
            return ToolOutcome("Refused: these citations are not in memory: "
                               + ", ".join(bad) + ". Cite attempt ids as #123 and statements "
                               "by their 20-hex fingerprint, as the database has them." + note,
                               is_error=True)
        if found and not cites:
            return ToolOutcome("Refused: found is true but nothing is cited. Cite the "
                               "attempts and statements the answer rests on.", is_error=True)
        return ToolOutcome("recorded", done=True, result=Recall(found, answer, cites))

    def _exists(self, cite: str) -> bool:
        conn = self.ws.conn
        if cite.startswith("#") and cite[1:].isdigit():
            return conn.execute("SELECT 1 FROM attempts WHERE id=?",
                                (int(cite[1:]),)).fetchone() is not None
        if FP_RE.match(cite):
            # A statement no one has tried yet has no memory row, but its node
            # carries the fingerprint: citing it is citing a real statement.
            return (conn.execute("SELECT 1 FROM statement_memory WHERE fingerprint=?",
                                 (cite,)).fetchone() is not None
                    or conn.execute("SELECT 1 FROM attempts WHERE fingerprint=? LIMIT 1",
                                    (cite,)).fetchone() is not None
                    or conn.execute("SELECT 1 FROM nodes WHERE json_extract(meta, "
                                    "'$.fingerprint')=? LIMIT 1", (cite,)).fetchone() is not None)
        return False

    def _is_event(self, cite: str) -> bool:
        return (cite.startswith("#") and cite[1:].isdigit() and self.ws.conn.execute(
            "SELECT 1 FROM events WHERE id=?", (int(cite[1:]),)).fetchone() is not None)


def normalize_cite(c: str) -> str:
    c = c.strip().strip("`").strip()
    if c.isdigit():
        return f"#{c}"
    if c.lower().startswith("fp "):
        c = c[3:].strip()
    return c


class MemoryRecall:
    """`ask(question)` -> a cited answer from memory, or None when recall failed.

    Callers fall back to the deterministic texts of `kb/memory.py` on None, so
    a recall that breaks costs an answer, never a run.
    """

    def __init__(self, cfg: Config, store: Store, llm: LLM, log=None):
        self.cfg, self.store, self.llm = cfg, store, llm
        self.log = log or (lambda m: None)
        self.spec = cfg.recall or cfg.verifier
        self.sub_spec = cfg.recall_sub or replace(
            self.spec, thinking=False, max_tokens=min(self.spec.max_tokens, 4000))

    # ------------------------------------------------------------ the cache
    def stamp(self) -> str:
        """Changes whenever memory does; an answer is reused only under the same one."""
        r = self.store.conn.execute(
            "SELECT (SELECT COALESCE(MAX(id), 0) FROM attempts) a,"
            " (SELECT COALESCE(MAX(updated_at), 0) FROM statement_memory) m,"
            " (SELECT COUNT(*) FROM nodes WHERE status='proved') p").fetchone()
        return f"{r['a']}:{r['m']:.3f}:{r['p']}"

    @staticmethod
    def key(question: str, scope: dict[str, Any]) -> str:
        raw = json.dumps({"q": " ".join(question.split()), "s": scope}, sort_keys=True)
        return hashlib.sha256(raw.encode()).hexdigest()[:32]

    def _cached(self, key: str, stamp: str) -> Recall | None:
        r = self.store.conn.execute(
            "SELECT * FROM recall_cache WHERE key=? AND stamp=?", (key, stamp)).fetchone()
        if r is None:
            return None
        return Recall(bool(r["found"]), r["answer"], json.loads(r["cites"] or "[]"),
                      turns=r["turns"], cached=True)

    def _keep(self, key: str, stamp: str, question: str, scope: dict, rec: Recall) -> None:
        with self.store.tx() as c:
            c.execute(
                "INSERT INTO recall_cache (key, stamp, question, scope, found, answer, cites,"
                " turns, subcalls, created_at) VALUES (?,?,?,?,?,?,?,?,?,?)"
                " ON CONFLICT(key) DO UPDATE SET stamp=excluded.stamp, found=excluded.found,"
                " answer=excluded.answer, cites=excluded.cites, turns=excluded.turns,"
                " subcalls=excluded.subcalls, created_at=excluded.created_at",
                (key, stamp, question, json.dumps(scope, sort_keys=True), int(rec.found),
                 rec.answer, json.dumps(rec.cites), rec.turns, rec.subcalls, time.time()))

    # --------------------------------------------------------------- asking
    def overview(self, scope: dict[str, Any]) -> str:
        c = self.store.conn
        kinds = ", ".join(f"{r['kind']}:{r['n']}" for r in c.execute(
            "SELECT kind, COUNT(*) n FROM attempts GROUP BY kind ORDER BY n DESC"))
        verdicts = ", ".join(f"{r['verdict']}:{r['n']}" for r in c.execute(
            "SELECT verdict, COUNT(*) n FROM statement_memory GROUP BY verdict ORDER BY n DESC"))
        events = c.execute("SELECT COUNT(*) FROM events").fetchone()[0]
        lines = [f"Memory now: attempts by kind {{{kinds or 'none'}}}; statement verdicts "
                 f"{{{verdicts or 'none'}}}; {events} audit-log events."]
        if scope.get("topic"):
            n = c.execute(
                "SELECT COUNT(*) FROM attempts a LEFT JOIN nodes n ON n.id=a.node_id"
                " WHERE COALESCE(json_extract(a.meta,'$.topic'), n.topic)=?",
                (scope["topic"],)).fetchone()[0]
            lines.append(f"Attempts in topic {scope['topic']!r}: {n}.")
        return "\n".join(lines)

    def ask(
        self,
        question: str,
        *,
        topic: str | None = None,
        node=None,
        use_cache: bool = True,
        max_turns: int | None = None,
    ) -> Recall | None:
        scope: dict[str, Any] = {}
        if topic:
            scope["topic"] = topic
        if node is not None:
            scope.update(node_id=node.id, name=node.name,
                         fingerprint=node.meta.get("fingerprint", ""), topic=node.topic)
        key, stamp = self.key(question, scope), self.stamp()
        if use_cache:
            hit = self._cached(key, stamp)
            if hit is not None:
                return hit

        def query(prompt: str) -> str:
            reply = self.llm.call(spec=self.sub_spec, system=SUB_SYSTEM,
                                  messages=[{"role": "user", "content": prompt}],
                                  agent="recall.sub")
            return reply.text or ""

        cfg = self.cfg
        ws = Workspace(cfg.db_path, query=query, rows=cfg.memory_recall_rows,
                       out_chars=cfg.memory_recall_output_chars,
                       cell_seconds=cfg.memory_recall_cell_seconds,
                       subcalls=cfg.memory_recall_subcalls,
                       sub_chars=cfg.memory_recall_sub_chars,
                       variables={"QUESTION": question, "SCOPE": dict(scope)})
        prompt = (f"## Question\n{question}\n\n## Scope (hints, not limits)\n"
                  f"{json.dumps(scope, ensure_ascii=False) if scope else '(none)'}\n\n"
                  f"{self.overview(scope)}")
        recaller = Recaller(cfg, self.spec, self.llm, self.store, ws, log=self.log)
        try:
            run: AgentRun = recaller.run(
                prompt, max_turns=max_turns or cfg.memory_recall_max_turns,
                node_id=scope.get("node_id"))
        except Exception as e:
            self.log(f"recall: failed: {e}")
            return None
        finally:
            ws.close()
        rec = run.result if run.ok else recaller.late
        if not isinstance(rec, Recall):
            self.log(f"recall: no answer ({run.reason})")
            return None
        rec.turns, rec.subcalls = run.turns, ws.subcalls
        try:
            self._keep(key, stamp, question, scope, rec)
        except Exception as e:
            self.log(f"recall: cache write failed: {e}")
        return rec
