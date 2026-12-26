"""Preload bundles: the proved knowledge base compiled into a chain of large
modules for a fresh REPL to import.

A REPL that imports every node's own module needs one memory map per module,
and Mathlib already takes ~52.6k of the kernel's 65,530 (`vm.max_map_count`),
so past ~12.4k modules the rest had to be replayed: ~25 minutes at every start
(2026-11-06). A bundle holds `repl_bundle_size` nodes in replay order, each as
a section of its own (as `ReplSession.commit` applies it), and imports the
bundle before it, so importing the last one brings the whole chain in a few
maps and seconds.

Bundles are compiled with plain `lean -o` into a directory of their own,
outside lake's build: no build lock, no effect on the `lake build` that
decides whether a proof stands. That build, of every node's own module, is
unchanged; a bundle only spares the REPL the replay.

What can go wrong is a bundle that no longer says what the knowledge base
does. `chain.json` keeps, for each bundle, the id and source hash of every
node in it, and for the chain the hash of what all of them were compiled
against (toolchain, Mathlib, the prelude's .oleans, the options). A REPL uses
the longest prefix of the chain whose nodes all still occur with exactly
the same sources in the replay log. Like ReplSession.sync, it replays any
new entries in log order even when inserted before the old ones. A changed
or removed node still invalidates its bundle and every later one. A bundle's
module name is a hash of its content and its predecessor's, so a bundle file
never changes once written. A REPL starting while one is built reads either
the old chain or the new.

Only nodes first proved `repl_bundle_min_age_h` ago go in: on the 30 days to
2026-11-06 every change to a proved node's source came within 72 hours of its
proof, 21 of 25 within the hour, and a change inside the chain rebuilds from
there on.
"""
from __future__ import annotations

import fcntl
import hashlib
import json
import os
import re
import shutil
import subprocess
import time
from pathlib import Path
from typing import Callable, Sequence

PKG = "AFTDBundle"

_SCOPE = re.compile(r"^(noncomputable section|section|namespace|mutual|end)\b\s*(\S*)")
_PRIVATE = re.compile(
    r"^\s*private\s+(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance|structure|inductive|class)"
    r"\s+([^\s:({\[]+)", re.M)
_ERROR_LINE = re.compile(r":(\d+):\d+: error")


def closers(src: str) -> list[str]:
    """The `end`s for the scopes a node's source leaves open: its module
    closes them at the end of the file, a section in a bundle does not."""
    stack: list[str | None] = []
    for line in src.splitlines():
        m = _SCOPE.match(line)
        if not m:
            continue
        kw, name = m.groups()
        if kw == "end":
            if stack:
                stack.pop()
        elif kw == "namespace":
            stack.append(name)
        elif kw == "mutual":
            stack.append(None)  # closed by its own `end`
        else:
            stack.append("" if kw == "noncomputable section" or not name else name)
    return ["end" if not n else f"end {n}" for n in reversed(stack) if n is not None]


def source_hash(src: str) -> str:
    return hashlib.sha256(src.encode()).hexdigest()[:20]


def group(entries: Sequence[tuple[str, str]], size: int) -> list[list[tuple[str, str]]]:
    """Consecutive groups of at most `size` (id, source); a node with a
    `private` name another node of the group has starts a new one (two
    private declarations of one name clash in one module)."""
    out: list[list[tuple[str, str]]] = []
    cur: list[tuple[str, str]] = []
    privs: set[str] = set()
    for node_id, src in entries:
        names = set(_PRIVATE.findall(src))
        if cur and (len(cur) >= size or names & privs):
            out.append(cur)
            cur, privs = [], set()
        cur.append((node_id, src))
        privs |= names
    if cur:
        out.append(cur)
    return out


class Bundles:
    def __init__(self, cfg, root: Path, prelude_imports: Sequence[str],
                 log: Callable[[str], None] | None = None):
        self.cfg = cfg
        self.root = Path(root)
        self.dir = Path(cfg.repl_bundle_dir) if cfg.repl_bundle_dir else self.root / ".lake" / "aftd-bundles"
        self.prelude = list(dict.fromkeys(prelude_imports))
        self.log = log or (lambda m: None)

    # ----------------------------------------------------------------- state
    @property
    def chain_path(self) -> Path:
        return self.dir / "chain.json"

    def module_file(self, module: str, ext: str) -> Path:
        return self.dir / (module.replace(".", "/") + ext)

    def options(self) -> dict[str, str]:
        """The lakefile's leanOptions, which `lake build` and the REPL apply."""
        return {"maxHeartbeats": str(self.cfg.max_heartbeats),
                "maxRecDepth": str(self.cfg.max_rec_depth),
                **{k: str(v).lower() if isinstance(v, bool) else str(v)
                   for k, v in (self.cfg.lean_options or {}).items()}}

    def base_key(self) -> str:
        """What every bundle was compiled against: the toolchain, the
        dependencies' revisions, the prelude's own .oleans, the options."""
        h = hashlib.sha256()
        for name in ("lean-toolchain", "lake-manifest.json"):
            p = self.root / name
            h.update(name.encode() + b"\0" + (p.read_bytes() if p.exists() else b"-") + b"\0")
        for m in self.prelude:
            h.update(m.encode() + b"\0")
            if m.split(".")[0] == "AFTD":
                olean = self.root / ".lake/build/lib/lean" / (m.replace(".", "/") + ".olean")
                h.update(hashlib.sha256(olean.read_bytes()).digest() if olean.exists() else b"-")
        h.update(json.dumps(self.options(), sort_keys=True).encode())
        return h.hexdigest()[:20]

    def read_chain(self) -> dict:
        try:
            chain = json.loads(self.chain_path.read_text())
            if isinstance(chain.get("bundles"), list):
                return chain
        except (OSError, ValueError, AttributeError):
            pass
        return {"base": "", "bundles": []}

    def _write_chain(self, chain: dict) -> None:
        tmp = self.chain_path.with_name(f".chain.{os.getpid()}.tmp")
        tmp.write_text(json.dumps(chain))
        tmp.replace(self.chain_path)

    def _matching_prefix(self, log: Sequence[tuple[str, str]], chain: dict,
                         base: str | None = None) -> tuple[int, list[tuple[str, str]]]:
        """Return the entries in compiled order. A new proof can move an old
        node after it in topological order without changing any Lean source."""
        if not chain["bundles"] or chain.get("base") != (base or self.base_key()):
            return 0, []
        sources = dict(log)
        if len(sources) != len(log):
            return 0, []
        applied = []
        for k, b in enumerate(chain["bundles"]):
            if not self.module_file(b["module"], ".olean").exists():
                return k, applied
            batch = []
            for node_id, digest in b["nodes"]:
                src = sources.pop(node_id, None)
                if src is None or source_hash(src) != digest:
                    return k, applied
                batch.append((node_id, src))
            applied.extend(batch)
        return len(chain["bundles"]), applied

    def valid_prefix(self, log: Sequence[tuple[str, str]], chain: dict | None = None,
                     base: str | None = None) -> tuple[int, int]:
        """Counts of matching bundles and the log entries they cover."""
        k, entries = self._matching_prefix(log, chain if chain is not None else self.read_chain(), base)
        return k, len(entries)

    def preload(self, log: Sequence[tuple[str, str]]) -> tuple[list[tuple[str, str]], list[str]]:
        """What a fresh REPL imports: (the log entries the bundles hold, the
        last bundle's module), or nothing."""
        chain = self.read_chain()
        k, entries = self._matching_prefix(log, chain)
        if not k:
            return [], []
        return entries, [chain["bundles"][k - 1]["module"]]

    # ---------------------------------------------------------------- build
    def build(self, nodes, first_proved: dict[str, float], *, now: float | None = None,
              max_bundles: int | None = None) -> str:
        """Bring the chain up to the proved nodes old enough to seal; at most
        `max_bundles` new bundles. `nodes` in replay order. One builder at a
        time; another finds the lock taken and leaves. What it did, in a line."""
        cfg = self.cfg
        now = time.time() if now is None else now
        max_bundles = cfg.repl_bundle_max_per_run if max_bundles is None else max_bundles
        self.dir.mkdir(parents=True, exist_ok=True)
        (self.dir / PKG).mkdir(exist_ok=True)
        with open(self.dir / ".build.lock", "w") as lock:
            try:
                fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except OSError:
                return "another build is running"
            log = [(n.id, n.source()) for n in nodes]
            base = self.base_key()
            chain = self.read_chain()
            if chain.get("base") != base:
                if chain["bundles"]:
                    self.log("bundles: the toolchain, Mathlib or the prelude changed; rebuilding the chain")
                chain = {"base": base, "bundles": []}
            k, entries = self._matching_prefix(log, chain, base)
            sealed = {i for i, _ in entries}
            pending = [(i, src) for i, src in log if i not in sealed]
            if k < len(chain["bundles"]):
                self.log(f"bundles: {chain['bundles'][k]['module']} no longer matches the knowledge base; "
                         f"rebuilding from it ({len(chain['bundles']) - k} bundles)")
                chain["bundles"] = chain["bundles"][:k]
                chain.pop("stuck", None)
                self._write_chain(chain)
            min_age = cfg.repl_bundle_min_age_h * 3600
            cut = 0
            for node in nodes:
                if node.id in sealed:
                    continue
                if now - first_proved.get(node.id, node.created_at) < min_age:
                    break
                cut += 1
            stuck = chain.get("stuck")
            if stuck and pending and [pending[0][0], source_hash(pending[0][1])] == stuck["node"]:
                return f"stuck at {stuck['node'][0]}: {stuck['error'][:200]}"
            if cut < max(1, cfg.repl_bundle_min_batch):
                self._gc(chain)
                return f"{k} bundles hold {len(entries)} nodes; {cut} waiting to seal"
            built = 0
            prev = chain["bundles"][-1]["module"] if chain["bundles"] else None
            for g in group(pending[:cut], cfg.repl_bundle_size):
                if built >= max_bundles:
                    break
                ok, entry, error, bad = self._compile(g, prev, base)
                if not ok and bad:  # cut the bundle before the node that failed
                    self.log(f"bundles: {bad} does not compile in a bundle: {error[:300]}")
                    head = g[:[i for i, _ in g].index(bad)]
                    ok, entry, error, _ = self._compile(head, prev, base) if head else (False, None, error, bad)
                    if ok:
                        chain["bundles"].append(entry)
                        built += 1
                    failed = next((e for e in g if e[0] == bad), g[0])
                    chain["stuck"] = {"node": [failed[0], source_hash(failed[1])], "error": error[:2000]}
                    self._write_chain(chain)
                    break
                if not ok:
                    self.log(f"bundles: compiling a bundle failed: {error[:500]}")
                    break
                if self.base_key() != base:  # the prelude was rebuilt meanwhile
                    self.log("bundles: the prelude changed during the build; stopping")
                    break
                chain["bundles"].append(entry)
                chain.pop("stuck", None)
                self._write_chain(chain)
                built += 1
                prev = entry["module"]
            self._gc(chain)
            held = sum(len(b["nodes"]) for b in chain["bundles"])
            return f"built {built} bundles; {len(chain['bundles'])} hold {held} nodes"

    def _compile(self, g: list[tuple[str, str]], prev: str | None, base: str):
        """(ok, chain entry, error text, id of the node the error is in)."""
        nodes = [[i, source_hash(s)] for i, s in g]
        key = hashlib.sha256(json.dumps([base, prev, nodes]).encode()).hexdigest()[:16]
        module = f"{PKG}.B{key}"
        entry = {"module": module, "nodes": nodes, "built": time.time()}
        src_file, olean = self.module_file(module, ".lean"), self.module_file(module, ".olean")
        if olean.exists():  # the same content was built before
            return True, entry, "", None
        header = [*self.prelude, *([prev] if prev else [])]
        parts = ["\n".join(f"import {m}" for m in header), ""]
        starts: list[tuple[int, str]] = []
        for node_id, src in g:
            src = src.rstrip()
            starts.append((sum(p.count("\n") + 1 for p in parts) + 1, node_id))
            parts += [f"-- node {node_id}", "section", src, *closers(src), "end", ""]
        src_file.write_text("\n".join(parts))
        flags = [a for k, v in self.options().items() for a in ("-D", f"{k}={v}")]
        lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
        env = {**os.environ, "LEAN_NUM_THREADS": str(self.cfg.repl_bundle_threads),
               "LEAN_PATH": os.pathsep.join([str(self.dir), *filter(None, [os.environ.get("LEAN_PATH")])])}
        t0 = time.time()
        tmp = olean.with_name(f".{olean.name}.{os.getpid()}.tmp")
        try:
            p = subprocess.run(
                [lake, "env", "lean", *flags, "-R", str(self.dir), str(src_file), "-o", str(tmp)],
                cwd=self.root, capture_output=True, text=True, env=env,
                timeout=self.cfg.repl_bundle_timeout, preexec_fn=lambda: os.nice(19))
        except subprocess.TimeoutExpired:
            tmp.unlink(missing_ok=True)
            return False, None, f"timed out after {self.cfg.repl_bundle_timeout}s", None
        out = p.stdout + p.stderr
        if p.returncode != 0 or not tmp.exists():
            tmp.unlink(missing_ok=True)
            bad = None
            m = _ERROR_LINE.search(out)
            if m:
                line = int(m.group(1))
                bad = next((i for start, i in reversed(starts) if start <= line), None)
            return False, None, out[-3000:], bad
        tmp.replace(olean)
        self.log(f"bundles: {module}: {len(g)} nodes in {time.time() - t0:.0f}s")
        return True, entry, "", None

    def _gc(self, chain: dict, keep_s: float = 86400) -> None:
        """Remove bundle files no chain uses for a day (a REPL may be importing
        one that was just replaced; Linux keeps an open file till it closes)."""
        live = {b["module"].split(".")[-1] for b in chain["bundles"]}
        now = time.time()
        for f in (self.dir / PKG).glob("*"):
            stem = f.name.split(".")[0] or f.name.split(".")[1]
            if stem in live:
                continue
            try:
                age = now - f.lstat().st_mtime
            except FileNotFoundError:
                continue  # another cleanup removed it after globbing
            if age > keep_s:
                f.unlink(missing_ok=True)
