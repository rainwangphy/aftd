#!/usr/bin/env python3
"""Does recall find what word matching misses? Scored against known answers.

Each question in `scripts/recall_eval.json` names what a good answer must
surface. Two readers are scored on them:

  words    what an agent sees today: `memory_search` with the query it would
           type, plus the Proposer's topic-failure list (Jaccard against the
           question) and the Manager's near-duplicate list. No model calls.
  recall   the Recaller (agents/recall.py) asked the question in words.

    python3 scripts/eval_recall.py                 # words only, free
    python3 scripts/eval_recall.py --recall        # both; costs model calls
    python3 scripts/eval_recall.py --recall --only sunflower,konig -v

A target counts as found when any of its fingerprint, attempt ids (#N) or
names appears in the reader's text. A question with no targets is right for
recall when it says found=false; word matching cannot abstain, so it is not
scored there.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from aftd.agents.recall import MemoryRecall  # noqa: E402
from aftd.config import Config  # noqa: E402
from aftd.kb import Store  # noqa: E402
from aftd.kb.memory import Memory  # noqa: E402
from aftd.llm import estimate_cost, make_llm  # noqa: E402


def identifiers(store: Store, target: dict) -> list[str]:
    ids = []
    if target.get("fp"):
        ids.append(target["fp"])
        r = store.conn.execute("SELECT names FROM statement_memory WHERE fingerprint=?",
                               (target["fp"],)).fetchone()
        ids += json.loads(r["names"]) if r else []
    for a in target.get("attempts") or []:
        ids.append(f"#{a}")
        r = store.conn.execute("SELECT name FROM attempts WHERE id=?", (a,)).fetchone()
        if r and r["name"]:
            ids.append(r["name"])
    return list(dict.fromkeys(ids))


def hit(text: str, ids: list[str]) -> bool:
    for i in ids:
        if i.startswith("#"):
            if re.search(re.escape(i) + r"(?!\d)", text):
                return True
        elif re.search(r"(?<![\w'])" + re.escape(i) + r"(?![\w'])", text):
            return True
    return False


def words_text(mem: Memory, item: dict) -> str:
    parts = [mem.search_all(item["search"])]
    if item.get("topic"):
        parts.append(mem.topic_failures_text(item["topic"], focus=item["question"]))
    for sim, row in mem.near(item["question"], topic=item.get("topic") or None):
        parts.append(f"{'/'.join(row['names'])} {row['fingerprint']}")
    return "\n".join(p for p in parts if p)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--config", default=None)
    ap.add_argument("--set", default=str(ROOT / "scripts" / "recall_eval.json"))
    ap.add_argument("--recall", action="store_true", help="also run the Recaller (model calls)")
    ap.add_argument("--only", default="", help="comma-separated item ids")
    ap.add_argument("--cache", action="store_true", help="reuse cached recall answers")
    ap.add_argument("-v", "--verbose", action="store_true")
    args = ap.parse_args()

    cfg = Config.load(args.config)
    store = Store(cfg.db_path)
    mem = Memory(cfg, store)
    items = json.loads(Path(args.set).read_text())["items"]
    if args.only:
        keep = set(args.only.split(","))
        items = [i for i in items if i["id"] in keep]

    spent = [0.0]

    def on_usage(agent, model, usage):
        store.record_usage(agent, model, usage)
        spent[0] += estimate_cost(
            model, getattr(usage, "input_tokens", 0) or 0,
            getattr(usage, "output_tokens", 0) or 0,
            getattr(usage, "cache_read_input_tokens", 0) or 0,
            getattr(usage, "cache_creation_input_tokens", 0) or 0)

    recall = None
    if args.recall:
        recall = MemoryRecall(cfg, store, make_llm(cfg, log=print, on_usage=on_usage),
                              log=print)
        print(f"recall: {recall.spec.model} (sub-calls {recall.sub_spec.model})")

    tot = {"words": [0, 0], "recall": [0, 0], "abstain": [0, 0]}
    for item in items:
        targets = [identifiers(store, t) for t in item["targets"]]
        w = words_text(mem, item)
        w_hits = [hit(w, ids) for ids in targets]
        line = f"{item['id']:<15}"
        if targets:
            tot["words"][0] += sum(w_hits)
            tot["words"][1] += len(targets)
            line += f" words {sum(w_hits)}/{len(targets)} ({len(w):>5} chars)"
        else:
            line += f" words  -  ({len(w):>5} chars)"
        if recall is not None:
            t0, c0 = time.time(), spent[0]
            rec = recall.ask(item["question"], topic=item.get("topic") or None,
                             use_cache=args.cache)
            text = "" if rec is None else f"{rec.answer}\n{' '.join(rec.cites)}"
            if targets:
                r_hits = [hit(text, ids) for ids in targets]
                tot["recall"][0] += sum(r_hits)
                tot["recall"][1] += len(targets)
                line += f"  recall {sum(r_hits)}/{len(targets)} ({len(text):>4} chars)"
            else:
                ok = rec is not None and not rec.found
                tot["abstain"][0] += int(ok)
                tot["abstain"][1] += 1
                line += f"  recall {'abstained' if ok else 'DID NOT abstain'}"
            line += (f"  [{'failed' if rec is None else f'{rec.turns} turns, {rec.subcalls} sub'}"
                     f", {time.time() - t0:.0f}s, ${spent[0] - c0:.3f}]")
            if args.verbose and rec is not None:
                line += "\n    " + rec.answer.replace("\n", "\n    ")
        print(line)

    def pct(a):
        return f"{a[0]}/{a[1]} ({a[0] / a[1]:.0%})" if a[1] else "-"

    print(f"\ntargets found -- words: {pct(tot['words'])}"
          + (f"   recall: {pct(tot['recall'])}   abstained when nothing: "
             f"{pct(tot['abstain'])}   cost ${spent[0]:.3f}" if recall else ""))
    return 0


if __name__ == "__main__":
    sys.exit(main())
