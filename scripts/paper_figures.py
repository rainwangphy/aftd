"""Data figures of the report, from one knowledge-base snapshot (read-only).

    python3 scripts/paper_figures.py /path/to/aftd-daily OUT

Reads state/kb.sqlite3, state/blog/*.json, state/campaigns and the configuration;
writes OUT/*.pdf and OUT/numbers.json (the numbers the text quotes).
Cut-off: the end of the reading day of 15 December 2026 (20:00, UTC+8).
"""
import collections, datetime, glob, json, os, re, sqlite3, sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.dates as mdates

ROOT = sys.argv[1] if len(sys.argv) > 1 else "../aftd-daily"
OUT = sys.argv[2] if len(sys.argv) > 2 else "."
c = sqlite3.connect(f"file:{ROOT}/state/kb.sqlite3?mode=ro", uri=True, timeout=10)
UTC = datetime.timezone.utc
TZ = 8 * 3600
CUT = datetime.datetime(2026, 12, 15, 12, 0, tzinfo=UTC).timestamp()     # 15 Dec 20:00 +08
START = datetime.datetime(2026, 10, 3, 12, 0, tzinfo=UTC).timestamp()    # 3 Oct 20:00 +08
JUDGED = datetime.datetime(2026, 11, 26, 16, 0, tzinfo=UTC).timestamp()  # 27 Nov 00:00 +08
ASTRA3 = datetime.date(2026, 12, 12)   # every Codex session on gpt-6.3-astra from this day


def rday(ts):   # a reading day runs 20:00-20:00 (UTC+8) and is named by the day it ends
    return datetime.datetime.fromtimestamp(ts + TZ + 4 * 3600, UTC).date()


BLUE, ORANGE, AQUA = "#257de0", "#f47230", "#00b894"
SEQ = {"low": "#84b9f3", "medium": "#257de0", "top": "#0e3d7e"}
INK, INK2, GRID, AXIS = "#1a1a1a", "#5f5f5f", "#e7e7e7", "#c2c2c2"
plt.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 7, "axes.edgecolor": AXIS, "axes.linewidth": 0.6,
    "axes.labelcolor": INK2, "xtick.color": INK2, "ytick.color": INK2, "text.color": INK,
    "axes.spines.top": False, "axes.spines.right": False, "xtick.major.width": 0.5,
    "ytick.major.width": 0.5, "xtick.major.size": 2.5, "ytick.major.size": 0, "pdf.fonttype": 42,
    "legend.frameon": False, "axes.titlesize": 7.5, "axes.titleweight": "bold", "axes.titlelocation": "left",
})
N = {}

# ---------------------------------------------------------------- the run
nodes = {}
for i, name, kind, status, origin in c.execute("SELECT id,name,kind,status,origin FROM nodes"):
    nodes[i] = (name, kind, status, (origin or "").lower())
first = {}
for nid, ts in c.execute("SELECT node_id, ts FROM events WHERE kind='node_proved' ORDER BY ts"):
    first.setdefault(nid, ts)


def who(origin):
    return "Codex" if "codex" in origin else "Claude Code" if "claude" in origin else "Cheap tier"


daily = collections.defaultdict(collections.Counter)
for nid, (name, kind, status, origin) in nodes.items():
    if status != "proved" or origin == "operator:import" or kind not in ("theorem", "lemma"):
        continue
    ts = first.get(nid)
    if ts is None or not (START <= ts < CUT):
        continue
    daily[rday(ts)][who(origin)] += 1
days = sorted(daily)
tot = collections.Counter()
for d in days:
    tot.update(daily[d])
N["run"] = {"days_with_theorems": len(days), "first": str(days[0]), "last": str(days[-1]),
            "theorems": sum(tot.values()), **tot,
            "last7_per_day": round(sum(sum(daily[d].values()) for d in days[-7:]) / 7),
            "outage_24_25_nov": [sum(daily[datetime.date(2026, 11, x)].values()) for x in (24, 25)]}

posts, dropped, tops = [], 0, []
for f in sorted(glob.glob(f"{ROOT}/state/blog/*.json")):
    d = json.load(open(f))
    # Posts carry the reading day they belong to, not a time.
    if d.get("date", "") > "2026-12-15":
        continue
    dropped += d.get("status") == "dropped"
    if d.get("status") == "approved" and d.get("tier") in SEQ:
        posts.append((datetime.date.fromisoformat(d["date"]), d["tier"]))
        if d["tier"] == "top":
            tops.append(d["slug"])
N["posts"] = dict(collections.Counter(t for _, t in posts))
N["posts"]["dropped"] = dropped
N["posts"]["tops"] = tops
N["posts"]["by_day_from_1_dec"] = {str(d): dict(collections.Counter(t for e, t in posts if e == d))
                                   for d in sorted({e for e, _ in posts if e >= datetime.date(2026, 12, 1)})}

fig, (a, b) = plt.subplots(2, 1, figsize=(7.2, 4.5), sharex=True, gridspec_kw={"height_ratios": [1.15, 1], "hspace": 0.28})
bottom = [0] * len(days)
for label, col in (("Cheap tier", BLUE), ("Claude Code", ORANGE), ("Codex", AQUA)):
    v = [daily[d][label] for d in days]
    a.bar(days, v, bottom=bottom, width=0.82, color=col, edgecolor="white", linewidth=0.35, label=label)
    bottom = [x + y for x, y in zip(bottom, v)]
a.set_ylabel("theorems per day")
a.set_title("a  Theorems proved each day, by who stated them")
a.yaxis.grid(True, color=GRID, linewidth=0.5); a.set_axisbelow(True)
a.legend(loc="upper left", ncol=3, handlelength=1.0, columnspacing=1.2, borderaxespad=0.2)
ymax = max(bottom)
a.set_ylim(0, ymax * 1.25)
for day, text, dy in ((datetime.date(2026, 10, 18), "agents run all day\n(17 Oct)", 0.60),
                      (datetime.date(2026, 11, 25), "frontier sessions\nblocked (24–25 Nov)", 1.02)):
    a.annotate(text, xy=(day, sum(daily[day].values()) + 6), xytext=(day, ymax * dy), ha="center", va="bottom",
               fontsize=6, color=INK2, arrowprops=dict(arrowstyle="-", color=INK2, lw=0.5))

t0, t1 = datetime.date(2026, 10, 4), datetime.date(2026, 12, 16)
span = [t0 + datetime.timedelta(n) for n in range((t1 - t0).days + 1)]
for tier in ("low", "medium", "top"):
    y = [sum(1 for d, t in posts if t == tier and d <= x) for x in span]
    b.step(span, y, where="post", color=SEQ[tier], linewidth=1.6)
    b.annotate(f"{tier} ({y[-1]})", xy=(span[-1], y[-1]), xytext=(4, 0), textcoords="offset points",
               va="center", fontsize=6.5, color=INK)
for day, text in ((datetime.date(2026, 10, 29), "first campaigns"),
                  (datetime.date(2026, 11, 28), "Lean judges progress;\nthe agent picks general goals"),
                  (datetime.date(2026, 12, 2), "follow-ups"),
                  (ASTRA3, "gpt-6.3-astra")):
    b.axvline(day, color=AXIS, linewidth=0.6, linestyle=(0, (3, 2)), zorder=0)
ytop = b.get_ylim()[1]
b.text(datetime.date(2026, 10, 29), ytop * 0.97, " first campaigns", fontsize=6, color=INK2, va="top", ha="left")
b.text(datetime.date(2026, 11, 28), ytop * 0.97, "Lean judges progress; \nthe agent picks general goals ", fontsize=6, color=INK2, va="top", ha="right")
b.text(datetime.date(2026, 12, 2), ytop * 0.97, " follow-ups", fontsize=6, color=INK2, va="top", ha="left")
b.text(ASTRA3, ytop * 0.40, " Codex on\n gpt-6.3-astra", fontsize=6, color=INK2, va="top", ha="left")
b.set_ylabel("results (cumulative)")
b.set_title("b  Results written up and approved, by tier")
b.yaxis.grid(True, color=GRID, linewidth=0.5); b.set_axisbelow(True)
b.xaxis.set_major_locator(mdates.WeekdayLocator(byweekday=mdates.SU))
b.xaxis.set_major_formatter(mdates.DateFormatter("%-d %b"))
b.set_xlim(t0 - datetime.timedelta(1), t1 + datetime.timedelta(7))
fig.savefig(f"{OUT}/run.pdf", bbox_inches="tight"); plt.close(fig)

# ---------------------------------------------------------------- campaigns
slate = json.load(open(f"{ROOT}/aftd.config.json")).get("codex_campaign") or []
past = [os.path.basename(f)[:-len(".postmortem.md")] for f in glob.glob(f"{ROOT}/state/campaigns/*.postmortem.md")]
for f in glob.glob(f"{ROOT}/state/aftd.config*.json*"):      # earlier slates
    try:
        past += json.load(open(f)).get("codex_campaign") or []
    except ValueError:
        pass
picked = set()
for f in glob.glob(f"{ROOT}/state/campaigns/picks-*.json"):
    try:
        picked |= {r["name"] for r in json.load(open(f)) if isinstance(r, dict) and r.get("name")}
    except ValueError:
        pass
MARK = re.compile(r"bottleneck\W{0,3}:\W{0,3}(moved|unchanged)", re.I)
byname = {v[0]: (k, v[2]) for k, v in nodes.items()}
camps = []
for name in sorted(set(slate) | set(past)):
    rows = c.execute("SELECT taken_at, closed_at, note, json_extract(meta,'$.harvest'), "
                     "json_extract(meta,'$.bottleneck_at_take') FROM inbox WHERE kind='deep' AND ref=? "
                     "AND taken_at>0 AND taken_at<? ORDER BY taken_at", (name, CUT)).fetchall()
    rows = [r for r in rows if not r[3]]
    if not rows:
        continue
    starts = [r[0] for r in rows]
    marks = []
    for i, (t, cl, note, _, snap) in enumerate(rows):
        nxt = starts[i + 1] if i + 1 < len(starts) else CUT
        snap = json.loads(snap) if snap else None
        if isinstance(snap, dict):       # Lean's mark: a named bottleneck statement proved before the next session
            ids = [byname[x][0] for x, st in snap.items() if st not in ("proved", "rejected") and x in byname]
            hit = ids and c.execute(f"SELECT 1 FROM events WHERE kind='node_proved' AND node_id IN ({','.join('?' * len(ids))}) "
                                    "AND ts>=? AND ts<? LIMIT 1", [*ids, t, nxt]).fetchone()
            marks.append("lean-moved" if hit else "lean-unchanged")
        else:                            # before 27 November: the session's own note
            m = MARK.search(note or "")
            marks.append("note-moved" if m and m.group(1).lower() == "moved" else "note-unchanged")
    status = byname.get(name, (None, ""))[1]
    settled_at = first.get(byname[name][0]) if name in byname and status == "proved" else None
    out = "proved" if status == "proved" and (settled_at or 0) < CUT else "refuted" if status == "rejected" else "open"
    group = 0 if starts[0] < JUDGED else 1 if name in picked else 2
    hours = sum(((cl or CUT) - t) for t, cl, *_ in rows) / 3600
    camps.append(dict(name=name, start=starts[0], marks=marks, out=out, group=group, hours=hours))
camps.sort(key=lambda x: (x["group"], x["start"]))
G = ["Begun before 27 November:\nprogress as the agent reported it",
     "Goals picked by the agent from 28 November:\nprogress judged by Lean",
     "Follow-ups of AFTD's own results,\nfrom 2 December"]
N["campaigns"] = {"n": len(camps), "sessions": sum(len(x["marks"]) for x in camps), "hours": round(sum(x["hours"] for x in camps))}
for g in range(3):
    cs = [x for x in camps if x["group"] == g]
    N["campaigns"][f"group{g}"] = {
        "n": len(cs), "sessions": sum(len(x["marks"]) for x in cs), "hours": round(sum(x["hours"] for x in cs)),
        "proved": sum(x["out"] == "proved" for x in cs), "refuted": sum(x["out"] == "refuted" for x in cs),
        "note_moved": sum(m == "note-moved" for x in cs for m in x["marks"]),
        "note_sessions": sum(m.startswith("note") for x in cs for m in x["marks"]),
        "note_moved_unsettled": sum(m == "note-moved" for x in cs if x["out"] == "open" for m in x["marks"]),
        "lean_moved": sum(m == "lean-moved" for x in cs for m in x["marks"]),
        "lean_sessions": sum(m.startswith("lean") for x in cs for m in x["marks"]),
        "median_sessions_settled": sorted(len(x["marks"]) for x in cs if x["out"] != "open")[len([x for x in cs if x["out"] != "open"]) // 2] if any(x["out"] != "open" for x in cs) else None,
        "names": [(x["name"], len(x["marks"]), x["out"], str(rday(x["start"])), round(x["hours"], 1)) for x in cs]}

LABEL = {"condorcet_dimension_le_three": "Condorcet dimension at most 3",
         "efx_four_agents_additive_exists": "EFX for four agents",
         "simple_graph_triangle_cover_number_le_two_mul_packing_number": "Tuza's conjecture",
         "bermond_thomassen_four_disjoint_cycles": "Bermond–Thomassen, four cycles",
         "simple_graph_ramsey_three_ten_forty": "R(3,10)",
         "digraph_small_quasi_kernel_exists": "small quasi-kernels",
         "shukla_hypercube_rips_collapsibility": "Shukla's conjecture",
         "even_linked_double_star_ramsey_conjecture": "Ramsey numbers of double stars",
         "pinwheel_cover_threshold_distinct_periods": "pinwheel covering threshold",
         "two_weakly_compatible_split_system_quadratic_bound": "2-weakly compatible split systems (top)",
         "multislope_ski_rental_cubic_perron_gap": "multislope ski rental (top)",
         "prescribed_signed_flow_lift_sharp_bound_at_connectivity": "lifting modular flows (medium)"}
COL = {"note-moved": ORANGE, "note-unchanged": "#dcdcdc", "lean-moved": BLUE, "lean-unchanged": "#dcdcdc"}
fig, ax = plt.subplots(figsize=(7.2, 6.9))
y = 0; yt = []; sep = []
for g in range(3):
    cs = [x for x in camps if x["group"] == g]
    ax.text(-0.6, y - 0.95, G[g].replace("\n", " "), fontsize=6.5, fontweight="bold", color=INK, va="center", ha="left")
    for x in cs:
        if g == 1 and rday(x["start"]) >= ASTRA3 and not any(rday(z["start"]) >= ASTRA3 for z in cs[:cs.index(x)]):
            ax.plot([0, 9.2], [y - 0.5] * 2, color=INK2, lw=0.5, ls=(0, (3, 2)))
            ax.text(9.4, y - 0.5, "from 12 December: every Codex session on gpt-6.3-astra", fontsize=5.8, color=INK2, va="center")
        for i, m in enumerate(x["marks"]):
            ax.add_patch(plt.Rectangle((i + 0.08, y - 0.36), 0.84, 0.72, color=COL[m], lw=0))
        n = len(x["marks"])
        if x["out"] == "proved":
            ax.plot([n + 0.55], [y], marker="o", ms=4.2, color=INK, mec="white", mew=0.5)
            ax.text(n + 1.0, y, "goal proved" + (": " + LABEL[x["name"]] if x["name"] in LABEL else ""), fontsize=5.8, va="center", color=INK)
        elif x["out"] == "refuted":
            ax.plot([n + 0.55], [y], marker="D", ms=3.6, color=INK, mec="white", mew=0.5)
            ax.text(n + 1.0, y, "goal refuted", fontsize=5.8, va="center", color=INK)
        if x["out"] == "open" and x["name"] in LABEL:
            ax.text(n + 0.4, y, LABEL[x["name"]], fontsize=5.8, va="center", color=INK2)
        yt.append(y); y += 1
    y += 1.7
ax.set_ylim(y - 1.9, -1.7); ax.set_xlim(-0.6, 19.5)
ax.set_yticks([]); ax.spines["left"].set_visible(False)
ax.set_xticks([i + 0.5 for i in range(0, 16, 2)]); ax.set_xticklabels([str(i + 1) for i in range(0, 16, 2)])
ax.set_xlabel("session of the campaign (each up to six hours)", loc="left")
h = [plt.Rectangle((0, 0), 1, 1, color=ORANGE), plt.Rectangle((0, 0), 1, 1, color=BLUE), plt.Rectangle((0, 0), 1, 1, color="#dcdcdc")]
ax.legend(h, ["the session's note says the bottleneck moved", "Lean proved the named bottleneck statement", "no progress on the bottleneck recorded"],
          loc="lower right", fontsize=6.2, handlelength=1.0, handleheight=0.9, borderaxespad=0.1)
fig.savefig(f"{OUT}/campaigns.pdf", bbox_inches="tight"); plt.close(fig)

# ---------------------------------------------------------------- from the literature to results
# Library counts on the morning of 16 December 2026 (the backup of 06:15), from
# scripts/paper_numbers.py (the agent's repository); approved posts to 15 December, from above.
Q = [("listed", 1721, 2015), ("stated in Lean", 69 + 310, 48 + 333), ("settled in Lean", 69, 48)]
tiers = collections.Counter(t for _, t in posts)
R = [("theorems proved,\nstated by AFTD", 11142), ("candidates for\nresearch level", 335),
     ("short paper\napproved", len(posts)), ("medium or top", tiers["medium"] + tiers["top"]), ("top", tiers["top"])]
fig, (a, b) = plt.subplots(1, 2, figsize=(7.2, 2.5), gridspec_kw={"wspace": 0.42, "width_ratios": [1, 1]})
hgt = 0.36
for i, (lab, p, o) in enumerate(Q):
    a.barh(i - hgt / 2 - 0.02, p, height=hgt, color=BLUE, label="posed in a paper" if i == 0 else None)
    a.barh(i + hgt / 2 + 0.02, o, height=hgt, color=ORANGE, label="posed by AFTD" if i == 0 else None)
    a.text(p * 1.12, i - hgt / 2 - 0.02, f"{p:,}", va="center", fontsize=6.5)
    a.text(o * 1.12, i + hgt / 2 + 0.02, f"{o:,}", va="center", fontsize=6.5)
a.set_yticks(range(len(Q))); a.set_yticklabels([q[0] for q in Q]); a.invert_yaxis()
a.set_xscale("log"); a.set_xlim(10, 12000); a.set_title("a  Open problems"); a.set_xlabel("entries (log scale)")
a.legend(loc="lower right", handlelength=1.0, fontsize=6.5)
for i, (lab, v) in enumerate(R):
    b.barh(i, v, height=0.62, color=SEQ["medium"])
    b.text(v * 1.15, i, f"{v:,}", va="center", fontsize=6.5)
b.set_yticks(range(len(R))); b.set_yticklabels([r[0] for r in R]); b.invert_yaxis()
b.set_xscale("log"); b.set_xlim(0.7, 60000); b.set_title("b  Results"); b.set_xlabel("results (log scale)")
for ax_ in (a, b):
    ax_.xaxis.grid(True, color=GRID, linewidth=0.5); ax_.set_axisbelow(True); ax_.tick_params(axis="y", colors=INK)
fig.savefig(f"{OUT}/funnel.pdf", bbox_inches="tight"); plt.close(fig)

# ---------------------------------------------------------------- memory and gates (numbers only)
q = lambda sql: c.execute(sql).fetchall()
N["gates"] = {
    "offline_rejected": q("SELECT count(*) FROM events WHERE kind='offline_rejected' AND ts<%f" % CUT)[0][0],
    "roundtrip": dict(q("SELECT outcome, count(*) FROM attempts WHERE kind='roundtrip' AND ts<%f GROUP BY 1" % CUT)),
    "memory_blocked": q("SELECT count(*) FROM attempts WHERE kind='propose' AND outcome='blocked' AND ts<%f" % CUT)[0][0],
    "prove": dict(q("SELECT outcome, count(*) FROM attempts WHERE kind='prove' AND ts<%f GROUP BY 1" % CUT)),
    "questions": dict(q("SELECT outcome, count(*) FROM attempts WHERE kind='question' AND ts<%f GROUP BY 1" % CUT)),
    # a state, not an event: the paper quotes the values of the morning of 8 December 2026
    # (disproved 65, false_claimed 65, out_of_reach 479); a later run counts later verdicts too
    "memory_verdicts": dict(q("SELECT verdict, count(*) FROM statement_memory GROUP BY 1")),
    "attempts_total": q("SELECT count(*) FROM attempts WHERE ts<%f" % CUT)[0][0],
    "experiments": q("SELECT count(*) FROM attempts WHERE kind='experiment' AND ts<%f" % CUT)[0][0],
}
json.dump(N, open(f"{OUT}/numbers.json", "w"), indent=1, default=str)
print(json.dumps({k: v for k, v in N.items()}, indent=1, default=str))
