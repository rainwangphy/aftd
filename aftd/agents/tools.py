"""Tools shared by more than one agent: retrieval and the Lean scratchpad."""

from __future__ import annotations

from ..kb.store import join_body
from ..lean import LeanEnv, banned_constructs, declared_names
from ..lean.source import prepend_helpers
from ..sandbox import Engine, _clip, engine, run_python, sage_configured, unavailable
from ..search import Corpus, Retrieval, fetch_arxiv
from .base import Tool, ToolOutcome
from .prompts import COMPUTING, COMPUTING_SAGE

_STR = {"type": "string"}


def retrieval_tools(r: Retrieval) -> list[Tool]:
    return [
        Tool(
            "kb_search",
            "Search the knowledge base (names, informal statements, Lean statements, "
            "topics). Use this before proposing anything, to avoid duplicates.",
            {
                "type": "object",
                "properties": {
                    "query": {**_STR, "description": "substring or keyword"},
                    "max_results": {"type": "integer", "default": 25},
                    "include_failed": {
                        "type": "boolean",
                        "default": False,
                        "description": "also show retired nodes, with why they were "
                        "retired -- set it when surveying what to propose",
                    },
                },
                "required": ["query"],
            },
            lambda a: ToolOutcome(
                r.kb_search(
                    a["query"],
                    max_results=int(a.get("max_results", 25)),
                    include_failed=bool(a.get("include_failed")),
                )
            ),
        ),
        Tool(
            "kb_show",
            "Show one knowledge-base node in full: status, dependencies, Lean "
            "statement, and optionally its proof.",
            {
                "type": "object",
                "properties": {
                    "name": _STR,
                    "with_proof": {"type": "boolean", "default": False},
                },
                "required": ["name"],
            },
            lambda a: ToolOutcome(
                r.kb_show(a["name"], with_proof=bool(a.get("with_proof")))
            ),
        ),
        Tool(
            "mathlib_find_decl",
            "Find Mathlib declarations whose NAME contains a fragment. This is how "
            "you confirm a lemma actually exists before using it.",
            {
                "type": "object",
                "properties": {
                    "name_fragment": _STR,
                    "max_results": {"type": "integer", "default": 40},
                },
                "required": ["name_fragment"],
            },
            lambda a: ToolOutcome(
                r.mathlib_find_decl(
                    a["name_fragment"], max_results=int(a.get("max_results", 40))
                )
            ),
        ),
        Tool(
            "mathlib_grep",
            "Regex search over the Mathlib source tree. Use it to find how a concept "
            "is stated, or which file defines it.",
            {
                "type": "object",
                "properties": {
                    "pattern": {**_STR, "description": "a regular expression"},
                    "path_glob": {
                        **_STR,
                        "description": "e.g. 'Computability/**' or '*Turing*'",
                    },
                    "max_results": {"type": "integer", "default": 30},
                },
                "required": ["pattern"],
            },
            lambda a: ToolOutcome(
                r.mathlib_grep(
                    a["pattern"],
                    path_glob=a.get("path_glob"),
                    max_results=int(a.get("max_results", 30)),
                )
            ),
        ),
        Tool(
            "mathlib_ls",
            "List a directory of the Mathlib source tree, e.g. 'Computability'. "
            "Use it to find out what a subject area already contains.",
            {
                "type": "object",
                "properties": {
                    "subdir": {**_STR, "description": "relative to Mathlib/"}
                },
                "required": [],
            },
            lambda a: ToolOutcome(r.mathlib_ls(a.get("subdir", ""))),
        ),
        Tool(
            "mathlib_file",
            "Read a slice of a Mathlib source file, e.g. "
            "'Mathlib/Computability/DFA.lean'.",
            {
                "type": "object",
                "properties": {
                    "path": _STR,
                    "start": {"type": "integer", "default": 1},
                    "count": {"type": "integer", "default": 120},
                },
                "required": ["path"],
            },
            lambda a: ToolOutcome(
                r.mathlib_file(
                    a["path"], int(a.get("start", 1)), int(a.get("count", 120))
                )
            ),
        ),
    ]


def literature_tools(corpus: Corpus, *, allow_fetch: bool = True) -> list[Tool]:
    """Read the papers the field actually uses, before formalizing anything.

    Statements written from the model's memory of a field drift: the hypotheses
    soften, the constants change, the names stop matching any textbook index.
    These tools are how a proposal gets anchored to a source a researcher would
    recognise.
    """

    def fetch(a: dict) -> ToolOutcome:
        ident = (a.get("arxiv_id") or "").strip()
        try:
            paper = fetch_arxiv(ident)
        except Exception as e:
            return ToolOutcome(
                f"Could not fetch {ident!r}: {type(e).__name__}: {e}. Work from the "
                f"references in the task prompt instead.",
                is_error=True,
            )
        dest = corpus.add_text(
            paper.text,
            slug=f"{paper.arxiv_id}-{paper.title}",
            subdir=(a.get("subdir") or "").strip(),
            title=paper.title,
            authors=paper.authors,
            source=f"arXiv:{paper.arxiv_id}",
            url=f"https://arxiv.org/abs/{paper.arxiv_id}",
            topics=(a.get("topics") or "").strip(),
        )
        rel = dest.relative_to(corpus.root)
        return ToolOutcome(
            f"Saved as {rel} -- {paper.title}\n"
            f"{'full text' if paper.body else 'ABSTRACT ONLY (no HTML on arXiv)'}, "
            f"{paper.text.count(chr(10)) + 1} lines. Read it with `paper_read`."
        )

    tools = [
        Tool(
            "paper_index",
            "List the papers and notes in the local corpus, with their titles and "
            "citations. Start here: it tells you what you can actually read.",
            {
                "type": "object",
                "properties": {
                    "topic": {
                        **_STR,
                        "description": "restrict to papers tagged with this topic",
                    }
                },
                "required": [],
            },
            lambda a: ToolOutcome(corpus.index(a.get("topic") or None)),
        ),
        Tool(
            "paper_search",
            "Case-insensitive regex search across the paper corpus. Use it to find "
            "how a source states a definition or a theorem, before you formalize it.",
            {
                "type": "object",
                "properties": {
                    "pattern": {**_STR, "description": "a regular expression"},
                    "path_glob": {**_STR, "description": "e.g. 'tcs/*'"},
                    "max_results": {"type": "integer", "default": 25},
                },
                "required": ["pattern"],
            },
            lambda a: ToolOutcome(
                corpus.search(
                    a["pattern"],
                    path_glob=a.get("path_glob"),
                    max_results=int(a.get("max_results", 25)),
                )
            ),
        ),
        Tool(
            "paper_read",
            "Read a slice of a paper in the corpus, by the path `paper_index` or "
            "`paper_search` gave you. Read around a hit before you rely on it: the "
            "hypotheses of a theorem are usually a few lines above its statement.",
            {
                "type": "object",
                "properties": {
                    "path": _STR,
                    "start": {"type": "integer", "default": 1},
                    "count": {"type": "integer", "default": 150},
                },
                "required": ["path"],
            },
            lambda a: ToolOutcome(
                corpus.read(a["path"], int(a.get("start", 1)), int(a.get("count", 150)))
            ),
        ),
    ]
    if allow_fetch:
        tools.append(
            Tool(
                "paper_fetch",
                "Pull a paper from arXiv into the corpus by id (e.g. '2301.04246') "
                "when the reference you need is not there yet. Metadata and abstract "
                "always; full text when arXiv has an HTML version.",
                {
                    "type": "object",
                    "properties": {
                        "arxiv_id": {**_STR, "description": "arXiv id or abs URL"},
                        "subdir": {
                            **_STR,
                            "description": "corpus subdirectory, e.g. the domain name",
                        },
                        "topics": {
                            **_STR,
                            "description": "comma-separated topic names to tag it with",
                        },
                    },
                    "required": ["arxiv_id"],
                },
                fetch,
            )
        )
    return tools


def lean_check_tool(env: LeanEnv, helpers: str = "") -> Tool:
    def run(a: dict) -> ToolOutcome:
        code = a.get("code", "")
        if not code.strip():
            return ToolOutcome("Empty code.", is_error=True)
        res = env.elaborate(prepend_helpers(code, helpers), allow_sorry=True)
        head = (
            f"elaborated in {res.elapsed:.2f}s -- "
            f"{'no errors' if res.ok else 'ERRORS'}\n"
        )
        return ToolOutcome(head + res.report(include_info=True))

    return Tool(
        "lean_check",
        "Elaborate arbitrary Lean 4 code against Mathlib plus everything already "
        "proved here, and return Lean's messages. `sorry` is allowed. This is your "
        "scratchpad: use it for `#check @foo`, `#print Foo`, `example ... := by "
        "exact?`, `open X in ...`, and for testing a tactic block before you submit "
        "it. It costs milliseconds -- use it freely.",
        {
            "type": "object",
            "properties": {
                "code": {**_STR, "description": "Lean 4 source, no `import` lines"}
            },
            "required": ["code"],
        },
        run,
    )


def compose_decl(statement: str, body: str = "") -> str:
    """Assemble a full declaration from a signature and an optional body."""
    statement = statement.strip().rstrip(":=").rstrip()
    body = (body or "").strip()
    if not body:
        return f"{statement} := by sorry"
    if body.startswith((":=", "where", "|")):
        return join_body(statement, body)
    return f"{statement} := {body}"


def check_statement_tool(env: LeanEnv, helpers: str = "") -> Tool:
    def run(a: dict) -> ToolOutcome:
        name = (a.get("name") or "").strip()
        statement = a.get("statement", "")
        body = a.get("body", "")
        src = prepend_helpers(compose_decl(statement, body), helpers)
        bad = banned_constructs(src)
        if bad:
            return ToolOutcome("Rejected: " + "; ".join(bad), is_error=True)
        names = declared_names(src)
        if name and name not in names:
            return ToolOutcome(
                f"The declaration you wrote defines {names or '(nothing)'}, but you "
                f"said its name is '{name}'. They must match.",
                is_error=True,
            )
        res = env.elaborate(src, allow_sorry=True)
        if not res.ok:
            return ToolOutcome("Statement does NOT elaborate:\n" + res.report())
        note = ""
        if name and not env.name_is_free(name):
            note = (
                f"\nWARNING: '{name}' already exists (in Mathlib or in the "
                f"knowledge base). Pick a different name or reuse the existing "
                f"declaration."
            )
        return ToolOutcome(f"Statement elaborates cleanly in {res.elapsed:.2f}s.{note}")

    return Tool(
        "check_statement",
        "Type-check a declaration's signature. For a theorem, give `statement` only "
        "(everything up to but not including `:=`) and it is compiled with `sorry`. "
        "For a definition, also give `body`. Returns Lean's errors. Every statement "
        "you submit must pass this first.",
        {
            "type": "object",
            "properties": {
                "name": {**_STR, "description": "the declaration's name"},
                "statement": {
                    **_STR,
                    "description": "e.g. `theorem foo (n : Nat) : n + 0 = n`",
                },
                "body": {
                    **_STR,
                    "description": "for definitions: `:= ...` or `where ...`",
                },
            },
            "required": ["name", "statement"],
        },
        run,
    )



def memory_search_tool(memory) -> Tool:
    """The first-hand record: what was tried, what failed, what was computed.

    The published knowledge base holds only what succeeded. Memory holds that
    and everything else -- statements refused or retired and why, every
    attempt's approach, experiments and their output -- so it is where to look
    before trying anything that may have been tried.
    """
    return Tool(
        "memory_search",
        "Search the long-term memory: statements tried here and refused or retired "
        "(with the reason and evidence), every recorded attempt's approach, and "
        "earlier experiments with their output. It holds more than the knowledge "
        "base, which keeps only what succeeded. Search it before proposing or "
        "trying something that may have been tried.",
        {
            "type": "object",
            "properties": {
                "query": {**_STR, "description": "substring: a name, a concept, a phrase"},
                "topic": _STR,
                "verdict": {
                    **_STR,
                    "description": "only statements with this verdict, e.g. "
                    "disproved, out_of_reach, trivial, duplicate_of",
                },
                "max_results": {"type": "integer", "default": 15},
            },
            "required": ["query"],
        },
        lambda a: ToolOutcome(
            memory.search_all(
                a.get("query", ""),
                topic=a.get("topic") or None,
                verdict=a.get("verdict") or None,
                limit=int(a.get("max_results", 15)),
            )
        ),
    )


def memory_ask_tools(agent, *, topic: str = "") -> list[Tool]:
    """`memory_ask` for this agent's run when recall is on (`memory_recall`), else []."""
    cfg = agent.cfg
    if not getattr(cfg, "memory_recall", False):
        return []
    from .recall import MemoryRecall

    recall = MemoryRecall(cfg, agent.store, agent.llm, log=agent.log)
    return [memory_ask_tool(recall, topic=topic, limit=cfg.memory_ask_per_run)]


def memory_ask_tool(recall, *, topic: str = "", limit: int = 0) -> Tool:
    """A question to memory, answered by the Recaller (agents/recall.py).

    `memory_search` matches words; this reads -- the same idea worded
    differently, the trail of a run, a failure that bears on a new statement.
    It costs model calls and a minute or more, so it is for what a search did
    not settle, and `limit` caps it per agent run (0: no cap).
    """
    used = [0]

    def run(a: dict) -> ToolOutcome:
        q = (a.get("question") or "").strip()
        if not q:
            return ToolOutcome("Empty question.", is_error=True)
        if limit and used[0] >= limit:
            return ToolOutcome(f"memory_ask is limited to {limit} question(s) per call and "
                               f"they are used; use memory_search.", is_error=True)
        used[0] += 1
        rec = recall.ask(q, topic=(a.get("topic") or topic or None))
        if rec is None:
            return ToolOutcome("Recall failed this time; use memory_search instead.",
                               is_error=True)
        return ToolOutcome(rec.render())

    return Tool(
        "memory_ask",
        "Ask long-term memory a question in words -- e.g. 'has anything like this "
        "statement failed before, and why', 'what did earlier attempts at X get "
        "stuck on'. A reader goes through the records (attempts, verdicts, run "
        "trails), including ones worded differently from your question, and answers "
        "with citations. Slower and costlier than memory_search: use it when a "
        "search did not settle the question.",
        {
            "type": "object",
            "properties": {
                "question": _STR,
                "topic": {**_STR, "description": "a hint, not a limit"},
            },
            "required": ["question"],
        },
        run,
    )


def experiment_tool(memory, env: LeanEnv, *, agent: str, topic: str = "") -> Tool:
    """`lean_check` whose result is kept: small cases, `#eval`, counterexample hunts.

    Computing before conjecturing is how a researcher finds the right
    statement -- and a computation nobody recorded is redone by the next agent.
    """

    def run(a: dict) -> ToolOutcome:
        code = a.get("code", "")
        if not code.strip():
            return ToolOutcome("Empty code.", is_error=True)
        res = env.elaborate(code, allow_sorry=True)
        out = res.report(include_info=True)
        aid = memory.record_attempt(
            kind="experiment",
            outcome="ok" if res.ok else "error",
            name=(a.get("about") or "").strip(),
            agent=agent,
            channel=a.get("channel") or "computation",
            approach=(a.get("question") or "").strip(),
            meta={"code": code[:8000], "output": out[:8000], "topic": topic},
        )
        return ToolOutcome(
            f"elaborated in {res.elapsed:.2f}s -- {'no errors' if res.ok else 'ERRORS'} "
            f"(recorded in memory as experiment {aid}; cite it by that id)\n{out}"
        )

    return Tool(
        "experiment",
        "Run a computation in Lean and keep the result in memory: `#eval` on small "
        "cases of a computable mirror, `decide` on an instance, a search for a "
        "counterexample. Use it before you conjecture -- to find out whether the "
        "statement holds for small parameters and what its exact form should be. "
        "Same Lean as `lean_check`; the difference is that this is recorded.",
        {
            "type": "object",
            "properties": {
                "question": {**_STR, "description": "what this computation is meant to find out"},
                "code": {**_STR, "description": "Lean 4 source, no `import` lines"},
                "channel": {
                    "type": "string",
                    "enum": ["toy_example", "counterexample", "computation"],
                },
                "about": {**_STR, "description": "the statement or node it concerns, if any"},
            },
            "required": ["question", "code"],
        },
        run,
    )


def computing(cfg) -> bool:
    """Whether the agents have `compute` (a compute environment and bubblewrap)."""
    return not unavailable(cfg.compute_python)


def computing_text(cfg) -> str:
    """The system prompt's section on computing: Sage's part only when it is configured."""
    return COMPUTING + (COMPUTING_SAGE if sage_configured(cfg) else "")


COMPUTE_LIBRARIES = (
    "SymPy (symbolic algebra, exact rationals, polynomials, sums, solve), NumPy/SciPy, "
    "mpmath, NetworkX (graphs), PySAT (`from pysat.solvers import Cadical153`), Z3 "
    "(`import z3`), OR-Tools CP-SAT (`from ortools.sat.python import cp_model`) and "
    "`scipy.optimize.milp` (integer programs), PARI/GP (`import cypari2; "
    "pari = cypari2.Pari()`: number theory), and nauty's `geng` (all graphs on n "
    "vertices up to isomorphism, e.g. `subprocess.run(['geng', '-c', '6'], "
    "capture_output=True)`, read with `networkx.from_graph6_bytes`)"
)

SAGE_LIBRARY = (
    "With `engine: \"sage\"` the script runs under SageMath instead (`from sage.all "
    "import *` first; plain Python syntax, so `2**3`, not `2^3`, and no `R.<x> = ...`: "
    "write `R = PolynomialRing(QQ, 'x'); x = R.gen()`). Worth its slower start for "
    "exact spectra and characteristic polynomials (`graphs.PetersenGraph()"
    ".adjacency_matrix().charpoly()`, `matrix(QQ, ...).eigenvalues()`, which are "
    "algebraic numbers, not floats), polynomial rings and ideals (Groebner bases, "
    "factoring over number fields and finite fields), groups (permutation groups, "
    "automorphism groups of graphs, through GAP), combinatorial designs, codes, posets "
    "and matroids, and Sage's graph theory (`graphs.nauty_geng('5 -c')`, chromatic and "
    "Tutte polynomials, `graphs.strongly_regular_graph`)"
)


def compute_tool(memory, cfg, *, agent: str, topic: str = "", max_runs: int = 0) -> Tool | None:
    """Python in a sandbox, for searches Lean's `#eval` is too slow for; recorded like `experiment`.

    `max_runs` (0: no limit) caps the runs of one agent call.
    """
    if not computing(cfg):
        return None
    sage = sage_configured(cfg)
    runs = [0]

    def run(a: dict) -> ToolOutcome:
        code = a.get("code", "")
        if not code.strip():
            return ToolOutcome("Empty code.", is_error=True)
        eng = engine(cfg, a.get("engine") or "python")
        if not isinstance(eng, Engine):
            return ToolOutcome(f"Cannot run it: {eng}.", is_error=True)
        if max_runs and runs[0] >= max_runs:
            return ToolOutcome(
                f"No more computing in this call: {max_runs} runs are the limit. Work with "
                f"what they showed.", is_error=True)
        runs[0] += 1
        res = run_python(code, python=eng.python, timeout=eng.timeout, sage=eng.sage,
                         mem_mb=cfg.compute_mem_mb, threads=cfg.compute_threads)
        out = res.report()
        if res.error:
            return ToolOutcome(out, is_error=True)
        aid = memory.record_attempt(
            kind="experiment",
            outcome="ok" if res.ok else "error",
            name=(a.get("about") or "").strip(),
            agent=agent,
            channel=a.get("channel") or "computation",
            approach=(a.get("question") or "").strip(),
            elapsed=res.elapsed,
            meta={"language": eng.name, "code": code[:8000], "output": _clip(out, 7800),
                  "topic": topic},
        )
        return ToolOutcome(f"(recorded in memory as experiment {aid}; cite it by that id)\n{out}")

    properties = {
        "question": {**_STR, "description": "what this computation is meant to find out"},
        "code": {**_STR, "description": "a Python 3 script; print the results"},
        "channel": {
            "type": "string",
            "enum": ["toy_example", "counterexample", "computation"],
        },
        "about": {**_STR, "description": "the statement or node it concerns, if any"},
    }
    if sage:
        properties["engine"] = {
            "type": "string", "enum": ["python", "sage"],
            "description": "\"python\" (the default) or \"sage\": SageMath, for exact "
                           "spectra, polynomial rings, groups and designs",
        }
    wall = f"{cfg.compute_timeout:.0f}s" + (
        f" ({engine(cfg, 'sage').timeout:.0f}s under Sage)" if sage else "")
    return Tool(
        "compute",
        "Run a Python script in a sandbox and keep the result in memory, like `experiment`: "
        "exhaustive search over small instances, a counterexample hunt, exact values for "
        "small parameters, symbolic simplification. Only when the answer would change what "
        "you do next" + (f"; at most {max_runs} runs in this call" if max_runs else "")
        + ". Available: " + COMPUTE_LIBRARIES + ". "
        + (SAGE_LIBRARY + ". " if sage else "")
        + f"No network, no files outside the working directory, {wall} "
        f"and {cfg.compute_mem_mb // 1024} GB at most; print what you want to see. "
        "What it finds is evidence, not a result: a counterexample or a value it finds "
        "still has to be written down in Lean (an explicit instance, checked by `decide` "
        "or a proof) before anything is claimed.",
        {
            "type": "object",
            "properties": properties,
            "required": ["question", "code"],
        },
        run,
    )
