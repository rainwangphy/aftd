"""A local index of what papers already ask, to look a question up before the
web is searched. `asked_index` in aftd.config.json names the database; "" is off.

python -m aftd.asked_index find [--before 2610] [-k 20] "the question in one plain sentence" ...
python -m aftd.asked_index add                  the scout's new papers
python -m aftd.asked_index build --from DIR     from scratch

It holds, for each paper, its abstract and its passages around "open question",
"conjecture", "we ask", ... The bulk comes from an arXiv library that ends in
August 2026 (DIR holds its *.jsonl: {id, t(itle), c(ategory), a(bstract), p:
[passages]}); `add` brings in what the scout has read since.

Ask in the plain one-sentence wording: on five questions with a known older source
it was among the first 20 each time, with the precise statement once. A hit is a
lead to read, not a verdict, and nothing found says little: the web check stays.
"""
from __future__ import annotations

import argparse
import glob
import json
import re
import sqlite3
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

LIBRARY_END = "2609"  # YYMM: earlier papers come with the library
ASKS = re.compile(
    r"open (?:question|problem)|conjectur|\b(?:remain|left|leave|still|is|are|seem)s? (?:widely |wide |completely |"
    r"largely )?open\b|known (?:whether|if)|unclear (?:whether|if)|(?:interesting|natural|tempting|worth) "
    r"(?:to |question|direction)|\bwe (?:ask|wonder)\b|future (?:work|research|direction)|"
    r"\\begin\{(?:question|conj|prob|openproblem|ques)", re.I)

STOP = set("""a about all an and any are as at be been between but by can cannot case do does each either every
exactly exist exists few first fixed for from given give good has have having holds how if in into is it its large larger
least less let like many matter may more most much must need no not number of on one only or other our over same say
set show small smaller some still such than that the their then there these they this those three through to true two under
up upper lower us value we what when whether which while who why will with without yes bound bounds question conjecture open
problem known new also already just rather even mere hold among genuinely really""".split())


def words(text: str) -> list[str]:
    """The content words of a question, LaTeX commands and one-letter names left out."""
    text = re.sub(r"\\[A-Za-z]+|\$[^$]*\$", " ", text)
    return list(dict.fromkeys(w for w in re.findall(r"[a-z]{3,}", text.lower()) if w not in STOP))


def passages(text: str, most: int = 30) -> list[str]:
    """The stretches of a paper around an open question or a conjecture."""
    out, end = [], -1
    for m in ASKS.finditer(text):
        if m.start() < end:
            continue
        end = m.start() + 450
        out.append(re.sub(r"\s+", " ", text[max(0, m.start() - 350):end]))
        if len(out) >= most:
            break
    return out


def add(db: Path, papers_dir: Path, titles: dict[str, str]) -> int:
    """The scout's papers (2611-01234-short-title.md) that are not in the index yet."""
    con = sqlite3.connect(db, timeout=60)
    with con:
        con.execute("create table if not exists scouted(paper text primary key)")
        have = {r[0] for r in con.execute("select paper from scouted")}
        n = 0
        for f in sorted(papers_dir.glob("*.md")):
            pid = f"{f.name[:4]}.{f.name[5:].split('-')[0]}"
            if pid in have or not f.name[:4].isdigit() or f.name[:4] < LIBRARY_END:
                continue
            text, title = f.read_text(errors="replace"), titles.get(pid, "")
            rows = [("abstract", text[:2500])] + [("asks", x) for x in passages(text)]
            con.executemany("insert into p values(?,?,?,?,?)", [(pid, "", k, title, b) for k, b in rows])
            con.execute("insert into scouted values(?)", (pid,))
            n += 1
    con.close()
    return n


def build(src: Path, db: Path) -> int:
    tmp = db.with_suffix(".tmp")
    tmp.unlink(missing_ok=True)
    con = sqlite3.connect(tmp)
    con.executescript("pragma journal_mode=off; pragma synchronous=off;"
                      "create virtual table p using fts5(paper unindexed, cat unindexed, kind unindexed,"
                      " title, body, tokenize='porter unicode61');")
    n = 0
    for f in sorted(glob.glob(str(src / "*.jsonl"))):
        rows = []
        with open(f) as fh:
            for line in fh:
                r = json.loads(line)
                rows += [(r["id"], r["c"], "abstract", r["t"], r["a"] or "")]
                rows += [(r["id"], r["c"], "asks", r["t"], x) for x in r["p"]]
        con.executemany("insert into p values(?,?,?,?,?)", rows)
        con.commit()
        n += len(rows)
    con.close()
    tmp.rename(db)
    return n


def find(con: sqlite3.Connection, question: str, k: int = 8, before: str = "") -> list[dict]:
    """The k papers whose passages share most (rare) words with the question, best passage each."""
    ws = words(question)[:24]
    if not ws:
        return []
    got = con.execute("select paper, cat, kind, title, body, bm25(p, 0, 0, 0, 2.0, 1.0) s from p where p match ?"
                      " order by s limit ?", (" OR ".join(f'"{w}"' for w in ws), 40 * k)).fetchall()
    out, seen = [], Counter()
    for paper, cat, kind, title, body, s in got:
        if before and paper[:4].isdigit() and paper[:4] >= before:
            continue
        seen[paper] += 1
        if seen[paper] == 1:
            out.append({"paper": paper, "cat": cat, "kind": kind, "title": title, "text": body, "score": -s})
    return out[:k]


def find_all(db: Path, questions: dict[str, str], k: int = 20, before: str = "",
             workers: int = 8) -> dict[str, list[dict]]:
    def one(q: str) -> list[dict]:
        con = sqlite3.connect(f"file:{db}?mode=ro", uri=True)
        try:
            return find(con, q, k, before)
        finally:
            con.close()

    with ThreadPoolExecutor(workers) as ex:
        return dict(zip(questions, ex.map(one, questions.values())))


def main() -> int:
    from .config import Config

    p = argparse.ArgumentParser(prog="python -m aftd.asked_index")
    p.add_argument("step", choices=["find", "add", "build"])
    p.add_argument("question", nargs="*")
    p.add_argument("--db", type=Path)
    p.add_argument("--from", dest="src", type=Path)
    p.add_argument("--before", default="", help="only papers before this YYMM")
    p.add_argument("-k", type=int, default=20)
    a = p.parse_args()
    cfg = Config.load()
    db = a.db or (Path(cfg.asked_index) if cfg.asked_index else None)
    if db is None or (a.step != "build" and not db.exists()):
        print("no local index here; search the web instead")
        return 0
    if a.step == "build":
        print(build(a.src, db), "passages")
    elif a.step == "add":
        con = sqlite3.connect(f"file:{cfg.db_path}?mode=ro", uri=True)
        titles = dict(con.execute("select arxiv_id, title from scouted_papers"))
        print(add(db, cfg.papers_dir / "scout", titles), "papers added")
    else:
        for q, hits in find_all(db, {q: q for q in a.question}, a.k, a.before).items():
            print("#", q)
            for h in hits:
                cut = slice(150, 650) if h["kind"] == "asks" else slice(0, 500)
                print(f"- arXiv:{h['paper']} ({h['kind']}) {h['title']}\n    {h['text'][cut]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
