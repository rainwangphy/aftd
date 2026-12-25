# 每日循环

## 每日循环：读论文 → Lean → 证明 → 解释 → 网站

`aftd daily`（`aftd/daily.py`）是一天的研究循环，每个 agent 做它在主循环里做的那部分：

1. **读**：Proposer 的 scout 读当天的新论文，把 open problem 记进清单（见下一节）。
2. **转成 Lean**：Proposer 挑清单里最有希望、还没形式化的 `daily_formalize` 条
   （按 tractability × interest），逐条写成 Lean：**问题本身**（`open_problem_role:
   statement`，证据说它是假的就写反命题 `negation`），加上 1–4 条**现在就能证的部分结果**
   （小规模情形、特例、单向），用 `depends_on` 连好。和平常一样过 Lean 类型检查、名字规则、
   双向往返验证。实在写不出忠实的形式化，Proposer 调 `report_unformalizable` 说明缺什么，
   这条以后不再尝试；两次都没留下主命题的也不再尝试。此外 Proposer 还会照 `aftd run`
   的方式，**从现有知识库出发**提出 `daily_kb_proposals` 批新命题（推广、逆命题、下一个
   情形）。未被证明的命题照样进知识库，只是标为未证明。

   **一个队列，两只手**：清单上的开放问题和论文结果（paper results）是同一个待陈述队列。
   Claude Code（每日第 2 步）先挑，开始和结束时运行 `aftd problems stating start|done`；
   daemon 的 formalize 线（`formalize_lane`，主线的模型，`formalize_cost_usd` 封顶）在
   CC 挑的时候等着，之后只接 CC 已经看过、没有写的条目：开放问题只写陈述（和可证的
   partial），论文结果写陈述，论文的证明思路作为 prover 的计划。两边写同样的链接、过同样
   的检查；节点的 `origin` 说明是谁写的，日报分开列出 CC 和 agents 各几条。主线因此只证明。

   **新问题**：Proposer 从知识库出发提问题，Referee 批准的进候选（`aftd candidates`），
   CC 在第 3 步审：采纳的进开放问题清单（再由上面的队列写成 Lean），不要的写明原因丢掉。

   **不用 CC**：`claude_code: false` 时 agents 做全部：formalize 线不等 CC，Referee 批准的
   问题直接进清单，CC 保留的证明全部交还 agents，`scripts/daily_cc.sh` 什么也不做。
3. **Manager 审查**：新声明先过 triage，不忠实、平凡、重复的在花证明之前拒掉（对清单问题
   的**新鲜**形式化，Manager 可以拒；维护者标的 open problem 仍然只能挂起）。
4. **证明**：Prover 从**整个就绪队列**里挑命题来证——今天提出的优先，其余按调度器的顺序
   （普通命题先于开放问题、失败次数少的先、interest 高的先），卡住就照常交给 Manager 拆引理。
   **Lean 接受的才标 proved**；没证出来的留在知识库里标为未证明（网站 Knowledgebase 页里
   以虚线卡片和 "not yet proved" 标出，可用 "Not yet proved" 筛选），之后继续。读论文和提
   命题最多用当天预算的 `daily_formalize_share`（0.4），其余留给证明和解释。
5. **解释**：Interpreter 为今天证出的每条定理写解释（存进 `meta.interpretation`，网站展示）。
6. **发布**：往 `platform/web/news.json` 写一条当天的 `daily` 新闻（证了什么、还开着什么、
   来自哪些论文；列为已证的声明必须是 Lean 验证过的，否则站点构建失败），只提交**本次运行
   产生的文件**（新 Lean 模块、news、清单；`AFTD.lean` 仅当它 import 的模块都已入库），
   推到 master，然后 `scripts/publish.py --push` 更新网站。

**按能力分工：常驻的 daemon 和前沿 agent。** 服务器上一天不是一次运行，而是几个常驻进程
（`aftd/daemon.py`，cron 每 5 分钟 `aftd daemon ensure`），各自一条 lane：

| lane | 做什么 |
|---|---|
| gemini | 便宜模型的 Prover 从就绪队列一条接一条地证，Manager 拆它证不出的；拆了还不行就交给前沿 agent 的 inbox |
| deepseek | 同样证明，用 deepseek-flash，只在 DeepSeek 的低价时段跑，自己的预算上限 |
| formalize | 把开放问题清单和论文结果写成 Lean 陈述；写不出来的交上 inbox |
| scheduler | 只管时钟，不调模型也不跑 Lean：每天 10:30 读一次论文（`read_at`）、每半小时开前沿 agent 的 session（`scripts/inbox_cc.sh`）、20:00 发布（新闻、提交、推送、网站、解释；周日加周报） |

每条 lane 有每日花费上限（`daemon_cost_usd` 等，记在磁盘上，重启不清零），以最低优先级跑在
机器上最闲的 `daemon_cores` 个核上。20:00 以后的工作算第二天的；每条 lane 做完手上这条后
用当天的代码重启。

**前沿 agent 的 inbox（`aftd/kb/inbox.py`）。** agents 做不了的——两次没写出忠实陈述的条目、
拆了还证不出的命题、Referee 批准的新问题、要审的博客、当天的研究线和出题——都是 inbox 里的一项，
附上 agents 试过什么、为什么交上来。`scripts/inbox_cc.sh` 每半小时开 session，最多 `cc_parallel`
个同时跑，第 k 个槽位用 `cc_agents` 里的第 k 个 agent：

- **Claude Code**（`claude -p`）在 `cc_hours`（11:30–19:30）里做 inbox 的全部，其他时间只做紧急项；
- **Codex**（`codex exec`，模型 `codex_model`、强度 `codex_effort`、速度 `codex_service_tier`）有自己的额度，按 `codex_hours`
  （默认全天）做。它跑在 Codex 的 workspace-write 沙箱里（打开网络，Lean 的 IR 目录可写），
  越出沙箱的操作交给 Codex 的自动审核（`--approve-for-me`）；`.codex/rules/frontier.rules`
  禁掉 force push、改历史、`rm -r`、`kill`、`sudo` 和发布步骤。

打开 `claude_checks_only` 后，这些全由 Codex 做，Claude Code 只负责检查：Codex 评为 `top` 的结果，要经
Claude Code 自己审过才以 top 发布；Codex 不能接的两类——网站发布失败、待审的问题——也归 Claude Code。为了不耽误每天的发布，Codex 到了额度上限，或一篇博客等了
`claude_review_after_hours`（2）小时还没人审，也由 Claude Code 接手。Codex 可以用多个账号：`codex_homes` 列出若干 CODEX_HOME 目录，每个各自登录一个账号；会话用第一个没到额度上限的账号（`scripts/codex_account.sh`），只有所有账号都到上限时才算 Codex 到了上限。
`codex_deep_parallel` 限制同时在做的 deep 项，到了上限，Codex 的 session 先做其他项。

打开 `claude_deep` 后，由 Claude Code 顶替 Codex（比如两个账号都没额度时）：inbox 的全部都归它，包括 deep 项。
`cc_agents` 和 `cc_parallel` 定同时开几个 session，`claude_model` 和 `claude_effort` 定模型和强度。

一个 session 用 `aftd inbox next` 一项一项地取（紧急的先，其余按价值），做完 `done`，做不了
`return` 写明原因（证明题回到 agents，14 天后连同 agents 放弃的一起重试）。代码坏了就修、跑测试、
单独提交到 master。agent 做到额度上限，只让这个 agent 停一小时。它加进知识库的东西记为
`operator:claude` 或 `operator:codex`。

**深挖队列（Codex 专属）。** 论文自己的开放猜想、它留下的那个情形，agents 够不着，陈述时就被
挂起；以前它们一次证明都没得到。现在它们进 inbox 的 `deep` 项（`aftd inbox deepen` 补满
`codex_deep_open` 条，按价值 × 可做性排），只有 Codex 拿，排在它别的项前面。一次给一条最多
`codex_deep_minutes`（180）分钟（Codex 的 session 本身 `codex_session_minutes`，300 分钟），
规则在 `scripts/codex_deep.md`：先读已知的和以前的尝试，算小情形、找反例，拆成引理（简单的交给
agents 的 lane 并行证），新证出的情形单独成为结果。做不完就 `return` 写下路线和卡点，命题继续
挂起；同一条最多 `codex_deep_sessions`（3）次，间隔 `codex_deep_retry_days`（3）天，下一次从
上一次的笔记接着做。单元测试：`tests/test_deep.py`。

**离线构建合并做。** 一条证明只有通过它模块的 `lake build` 才算数，而每个新起的 `lean` 都要
加载 Mathlib（这台机器上要几分钟）。所有 lane 共用一把构建锁，所以等锁的模块会一起构建：拿到
锁的那次把队列里的模块一次 `lake build`，lake 并行编译（一个模块 243 秒，三个一起 205 秒），
整批失败再逐个构建，每个模块的结论只算它自己的（`LeanEnv.lake_build_batched`）。

不用前沿 agent（`claude_code: false`）时 agents 做全部：什么也不交上来，Referee 批准的问题
直接采纳。没有 daemon 时，`scripts/daily.sh` 按旧的方式分步跑一天（`--step read|prove|publish|…`），
`scripts/daily_cc.sh` 让一个 Claude Code 会话驱动这些步骤。单元测试：`tests/test_daily.py`、
`tests/test_daemon.py`、`tests/test_inbox.py`。

**研究线（research threads，`aftd/kb/threads.py`）。** 每天都有新论文，一个需要好几天的难题被
写成 Lean、留给前沿 agent 之后，第二天就被新论文挤掉，再也没人碰。研究线就是对这样一个问题
的持续投入：一个目标（知识库里未证的定理）加一本日志。每天轮到的线各是前沿 agent inbox 里的
一项（规则在 `scripts/daily_claude_threads.md`）：
`aftd thread today` 给出今天轮到的线（最久没做的先，每天 `thread_per_day` 条），每条附目标、
日志、阶梯（目标下面已证和未证的命题，加上为这条线新加的、带 `"thread": "RT-n"` 的命题）、
记忆里的证明尝试和实验；从上一次日志的 `next` 接着做，做完必须 `aftd thread log RT-n --tried
--found --next`。有没有进展不看日志怎么写，看知识库：连续 `thread_stall_sessions`（3）次没有
任何一条命题被证出，这条线自动暂停，把位置让给别的问题（`resume` 要给理由）；目标被证明或被
反驳，自动关闭。同时最多 `thread_max_active`（3）条。单元测试：`tests/test_threads.py`。

## 每日读论文：open problem 清单

scout（`aftd/agents/scout.py`）是 Proposer 的阅读：把新论文里的 open problem 记进一张
清单。清单和 DAG 是分开的：论文结尾那句"我们不知道……是否成立"还不是 Lean 声明，把它
忠实地形式化是上面第 2 步的活。

```bash
python3 -m aftd scout                      # 一天的阅读：抓取 → 筛选 → 精读 → 写清单
python3 -m aftd scout --dry-run            # 只列出还没读过的新论文
python3 -m aftd scout --days 7 --max-papers 20
python3 -m aftd scout --arxiv 2610.01024 2609.17418   # 跳过抓取，直接读这几篇

python3 -m aftd problems                   # 列表（--status open --topic fair_division -v）
python3 -m aftd problems show OP-4
python3 -m aftd problems papers            # scout 读过 / 筛掉 / 跳过了哪些论文
python3 -m aftd problems set-status OP-4 dropped --note "trivial"
python3 -m aftd problems link OP-4 some_node --role partial
python3 -m aftd problems add --title ... --statement @q.txt --source arXiv:... --topic ...
python3 -m aftd problems export            # -> docs/open-problems.md（每次 scout 后自动重写）
```

**一次阅读分四步。**

1. **抓取。** arXiv 的 OAI-PMH（`oaipmh.arxiv.org`，arXiv 给批量抓取用的接口）：按
   `scout_categories`（默认 cs.GT、econ.TH、cs.DS、cs.CC、cs.DM）所在的分组（cs、econ、math）
   取窗口内公告的记录，编号不早于窗口起始月份的才算新论文（编号在公告时才分配，所以审核压了
   几周的论文也算，修订的旧论文不算）。**会议论文**也走 arXiv：作者会在 comment 里写 "Full
   version of the EC 2026 paper"、"to appear in SODA 2027"，所以 `scout_venues` 是"会议 →
   comment 短语"，在同一批记录的 comment 里连同年份一起匹配（DBLP 有反爬挑战，OpenAlex 的
   会议覆盖不全，这是唯一每天都可靠的办法）。OAI-PMH 失败时退回 arXiv 搜索 API（按提交日期
   窗口、`co:` 搜会议），再失败退回 rss.arxiv.org 的公告列表（美东午夜才重建，之前是上一次
   公告）。窗口是"最近 `scout_lookback_days` 天"，读过的论文记在 `scouted_papers` 里不再读。
   命中 `scout_avoid`（正则）的直接跳过。全文不走这些接口，见第 3 步。
2. **筛选。** 摘要每 40 篇一批交给模型，只留"有可形式化的数学内容，**且** 留了问题或
   有一个证明不长、对象可形式化的结果"的，并指定 topic（必须是课程表里的）。
3. **精读。** 全文进语料库 `papers/scout/`（之后 Proposer 也能 `paper_search` 它）。
   先机械地抽出"论文自己说哪里没解决"的段落——优先整段的 Open problems / Conclusion /
   Discussion / Future work 小节，其次是 "conjecture"、"remains open"、"we do not know" 等
   提示词附近的窗口——然后模型把它们写成清单条目。
   同时记下论文**已证明**、值得形式化的结果（每篇最多 3 条，主定理优先）：模型读的是机械抽出的
   前几个定理段落（`### Theorem 1.2 .` 之类的标题及其后的证明开头），每条要有原文摘录（同样逐字
   检查）、定理编号、自足的陈述和证明梗概。它们进 `paper_results` 表（`PR-n`），不进 open
   problem 清单，也不上网站的 open problems 页；每日待办（`logs/daily-<日期>.md`）里单列一节，
   形式化时用 `aftd add` 的 `paper_result: "PR-n"` 挂上，证明梗概自动成为 prover 的 `plan`。
4. **导出** `docs/open-problems.md`。

**两种条目，检查方式不同：**

| origin | 是什么 | 机械检查 |
|---|---|---|
| `stated` | 论文自己提出的：编号的猜想、明说的开放问题、它指出的上下界缺口 | `quote` 必须是原文摘录，忽略大小写/标点/空白后**逐字出现在全文里**（≥6 个词）。改写过的引文被拒，模型要么照抄原句，要么改成 `proposed` |
| `proposed` | scout 根据论文内容**自己提出**的：方法看起来能推广到的情形、单向刻画的另一半、下一个没处理的 n | 必须有 `rationale`（论文证了什么、没碰什么、为什么这是开放的）；每篇最多 2 条 |

另外：topic 必须存在；同标题、或同来源同位置的条目不重复收；论文**声称解决了**清单上已有
的某条，要附原文摘录，状态变成 `reported_solved`——那是论文的说法，不是我们的检查，只是
让 Proposer 别再花力气。

**状态。** 存储的只有 `open` / `reported_solved` / `dropped`；其余由知识库**推出**：有
链接节点即 `formalized`，链接为 `statement` 或 `negation` 的定理被 Lean 证明即
`settled_in_lean`。`partial`（特例、小规模情形、单向）证出来只算进展。清单里不会有别的
"已解决"。

**和 Proposer 的衔接。** 调度器给 Proposer 出题时，会把该 topic 下仍为 `open` 的条目
（按 tractability × interest 排，最多 `open_problems_in_prompt` 条）放进 prompt。Proposer
提交的定理可以带 `open_problem: "OP-4"` 和 `open_problem_role`：节点自动带上
`meta.open_problem`（不会被拒，只会挂起，拆分预算 6），清单条目自动链接、变成 `formalized`。
指向不存在、已 dropped / reported_solved / settled 的条目会被拒。

**每天跑。** 由 `aftd daily` 调用，也可以单独跑 `aftd scout`。

用 Proposer 的模型（`"scout": {...}` 可单独指定）。Gemini Flash 上一篇论文精读约 $0.05–0.08，
一天 10 篇加筛选约 $1。单元测试：`tests/test_scout.py`（秒级，不需要 Lean / API key / 网络）。

## 解释器：把 Lean 证明讲成人话

Lean 让结果可验证，但 Lean 证明是写给 Lean 看的。`obtain ⟨c, e⟩ :=
Nat.Partrec.Code.fixed_point₂ hf` 对懂的人是一次对角线论证，对其他人只是一串符号。
往返验证已经用自然语言说清了每条定理**断言什么**；解释器说的是**为什么成立**：
先给一段"证明思路"，再逐步讲，每一步都紧挨着它对应的那几行 Lean。

```bash
python3 -m aftd interpret --name self_halting_problem_undecidable   # 看一条
python3 -m aftd interpret --domain tcs --write                      # 一批，写回 meta
python3 -m aftd interpret --topic automata --write --lang 简体中文  # 换语言
python3 -m aftd interpret --all --write --out export/proofs.md      # 全部重写并导出
```

写回之后，`aftd export` 和 `scripts/board.py` 会在每条定理下面多出一个
"The proof, explained" 折叠块。

解释时 Lean 报告的逐 tactic 轨迹（每个 tactic 之前和之后的目标）也会存下来，放在数据库
的 `traces` 表里（不进 `nodes.meta`），快照时每条定理写成 `web/data/traces/<名字>.json`。
网站的定理页据此做成证明步进器：点一行 tactic，旁边显示 Lean 当时的假设和目标，
←/→ 逐步前进后退，和 Lean 的 infoview 一样，不需要任何模型。没解释过的定理用
`aftd trace` 补（只跑 Lean）。

**它不是验证器。** 证明是 Lean 验证的，解释只是阅读辅助，每处展示都会写明这一点。
正因为它是整个系统里唯一不被机器检查的输出，所以做了三件事让它尽量不出错、出错
也能被发现：

* **以 Lean 实际看到的东西为依据。** 默认会热身 REPL（约 90s），用 REPL 的
  `allTactics` 重新 elaborate 一遍证明，拿到**每一个 tactic 执行前的假设和目标**；
  证明里用到的每个库引理都 `#check` 一次，模型读到的是引理的**真实类型**，而不是
  凭名字猜。`--no-lean` 跳过这一步，秒开，但模型只能想象中间状态——输出里会注明。
* **机械检查，不靠模型。** 解释是结构化的（思路 + 若干步，每步引用行号区间和所用
  引理），所以可以直接检查：引用的行必须存在、步骤必须按源码顺序、**每个 tactic
  都得被某一步覆盖**、**提到的每个引理都必须真的出现在源码里**（证明里没有的引理，
  就是编造论证的信号）。这道检查就在它的终止工具 `submit_interpretation` 里，和
  Prover 的 `submit_proof` 跑 Lean 一样：不通过就拒收，问题作为工具结果打回，agent
  改了再交，最多 `interpreter_max_rounds` 次；仍不通过的会带着问题清单存下并标记
  FLAG，不会悄悄放过。接了 Lean 时它还有 `lean_check`，给的目标状态和引理类型不够
  用时可以自己查，而不是猜。
* **和源码绑定。** 存下的解释带着 Lean 源码的哈希；节点被改名或重证之后解释即失效，
  不会被当成当前证明的解释展示出来。

配置项（`interpreter` 不写时沿用 `verifier` 的模型，所以旧配置不用改）：

```json
{
  "interpreter": {"model": "claude-opus-5", "effort": "medium", "max_tokens": 16000},
  "interpreter_language": "English",
  "interpreter_max_rounds": 2,
  "interpreter_max_turns": 8
}
```

只解释定理：定义没有论证可讲，它的含义就是往返验证读回来的那段话。单元测试在
`tests/test_interpreter.py`（秒级，不需要 Lean / API key）。

### 周报：这一周 Lean 接受了什么

逐条解释说的是一个证明怎么走；每周来一次的读者要的是另一个视角，而且只有大约十分钟：
这周解决了哪些问题、在哪些领域、来自哪些论文、还有什么开着。另一种读者是从别人分享的
链接点进来的：只有两分钟，不懂任何领域的术语。这就是解释器的周报
（`aftd/agents/weekly.py`），页面分层排，读到哪一层都能停（`format: 3`）：

* **一分钟版**：一段摘要 + 按结论计数的记分板 + 3–5 条要点，每条带结论标签和一句
  **大白话**（`plain`）+ 代码算出的数字；
* **本周故事**（`lead`）：挑一条要点（不能是形式化），给外行讲两到四段，材料里给了具体
  实例时附一张小表（每个数都要在材料里）；
* 标题、摘要、故事、每条 `plain` **一个缩写都不许有**——这些是被转发的部分；
* **一览表**：按领域分组，每条结果一行：标题、结论（Proved / Disproved / Partial /
  New result / Formalized）、论文；
* **按领域的卡片**：每个领域一句"这周改变了什么"，每条结果一张卡：大白话一句、
  **Before / Now 两栏**（原来是什么状况、现在知道了什么；形式化则写"What is checked"，
  功劳归论文）、为什么重要、思路；链到 arXiv 和 Lean 定理，辅助定理折叠在下面；
* **仍开放的问题**和**术语表**。全文（不含术语表）不超过 2800 词，页面标出短版和全文
  两个阅读时间。
* **分享**：整份报告、故事、每条结果都有分享按钮（手机上调起系统分享，电脑上复制
  "一句话 + 链接"）；每条结果的锚点按主定理名取（`#r-<main>`），重新生成也不会变。
* **中文版**（`weekly_chinese`，默认开）：英文通过全部检查之后，另一次调用把短的几层
  （标题、摘要、故事、每条结果的标题和大白话、仍开放的问题）翻成中文，单独一页
  `weekly/<week>/zh/`，每条链回英文卡片和 Lean。翻译也过机械检查：每条结果按序都在、
  数字只能是英文里有的（故事里的表逐格对数）、arXiv 号、不出现人名和"等人"、不许
  "突破 / 首次"、缩写只能用英文版定义过的、字数上限。翻译不过关就不收，英文照常发布。

```bash
python3 -m aftd interpret --week                     # 含昨天的那一周（周一跑 = 刚结束的一周），只打印
python3 -m aftd interpret --week 2026-W40 --write    # 发布：网站 weekly/2026-W40/ 一页 + 一条 News
python3 -m aftd interpret --week 2026-10-01 --out export/weekly.md --lang 简体中文
```

和逐条解释同一个标准——材料由代码收集，模型只负责写，写出来的东西先过检查再保留：

* **材料**：首次 `node_proved` 落在这一周、公理全受信任的定理，按来源论文分组，带
  英文陈述、解释器已有的证明思路、**来源标签**（original / erratum / literature /
  lemma，见 `aftd/kb/provenance.py`）和引用；这周的 News 公告；这周提出但未证出的命题
  和新列入的开放问题。
* **机械检查**（终止工具 `submit_weekly_report`，不通过就带着全部理由打回）：
  - 每个字段有词数上限，全文 ≤ 2000 词，结果 ≤ 24 条，要点 1–5 条；
  - 一条结果只来自一篇论文；每条结果的定理都是本周 Lean 接受的，主定理不能是辅助引理；
  - **结论跟着来源标签走**：主定理是 literature（形式化）就只能标 Formalized、不能当要点；
    erratum 只能标 Disproved；
  - 正文里不能有反引号、Markdown、"major / breakthrough / the first …" 这类无据之词；
  - 不能出现所引论文作者的全名或 "et al."；
  - **不能编造**：arXiv 号、"Theorem 4.1 / Section 5" 这类引用、分数小数和两位以上的数
    （含 "twenty-one" 这种拼写的数）都必须在材料里出现（材料里的 "Thm 7" 算 "Theorem 7"）；
  - 缩写：常见的（EF1、EFX、MMS、PROP1、PJR+、OPT 等，见 `TERMS`）用代码里写好的定义，
    覆盖模型写的；其余缩写必须在术语表里，且其展开必须是材料里的原话——模型照字母猜的
    展开（包括正文里那种"首字母拼出缩写"的词组）一律打回。
* **复核**：机械检查通过后，另一次模型调用拿每张卡对照材料核对结论标签、方向、数字；
  它提出的问题必须附上材料里的**原句**，引不出原句的问题作废，引得出的打回给写作者。
* 最多 `weekly_max_rounds`（5）轮，仍不通过的标 FLAG，`--write` 拒绝发布；`weekly_review`
  可关掉复核。
* **站点同样把关**：报告存在 `platform/web/weekly/<week>.json`（`format: 3`，旧的 2 也能读），
  `build.py` 为每周生成一页（有中文版再加 `zh/` 一页），点名的声明不是 Lean 验证过的定理、
  结论标签不认识、格式版本不对、中文版条数和英文对不上，构建都会失败。

周报是 daily 之后单独的一步（`aftd daily --phase weekly`，`scripts/daily.sh` 在 `explain`
之后跑）：周日那天的 daily 发布完、解释写完，再写这一周（周一到周日）的周报，单独提交、
单独更新网站；月末最后一天同样写这个月的月报。`weekly_report` / `monthly_report` 设成 false
就不写。已有就不重写；周报失败不影响当天的发布。单元测试在 `tests/test_weekly.py`。

### 研究博客（`aftd/agents/blog.py`）

研究级成果（`aftd/kb/research.py` 判定：解决 / 否定开放问题、回答这里提出的问题、勘误、
记录了 `advance` 的部分结果）每条值得一篇像短论文一样的文章，放在网站 Knowledgebase
右边的 **Research Blogs**：摘要、引言（问题从哪篇论文来、已知什么）、主结果（网站从知识库
放入主定理的 Lean 陈述）、证明思路、讨论、参考文献。

* **故事**：最近 `blog_days`（默认 7）天首次证出的研究级成果，按开放问题条目、否则按论文、
  否则按定理本身分组，一组一篇；素材由代码收集（英文陈述、Lean 陈述、研究级理由、解释器的
  证明思路、依赖的引理、条目原文、论文标题）。
* **起草**：每天 explain 步骤之后，解释器的模型起草；`submit_post` 机械检查（各节非空且
  不超字数、反引号里的名字必须在素材里、arXiv 号必须在素材里、不出现作者名和 "et al."、
  不许 "breakthrough / first"），再由第二次调用对照素材审读，能给出原文引语的问题打回。
* **审稿**：草稿在 `state/blog/<slug>.json`，不上网站。CC 每天第 1 步之后审
  （`scripts/daily_claude_blog.md`）：改 JSON 里的文字，`aftd blog approve` 重新检查后写到
  `platform/web/blog/`，20:00 发布时上线；不值得的 `aftd blog drop --why`。
  `claude_code: false` 时，通过检查的草稿直接批准。
* **推文**：谁把结果评为 top，谁就写它的推文（`--tweet`）。AFTD 不自己发：
  `aftd blog tweets` 列出还没发的，每条附一个打开 X 并填好文字的链接。

```bash
python3 -m aftd blog list                # 待审的草稿
python3 -m aftd blog show SLUG           # 一篇，Markdown，附要编辑的文件
python3 -m aftd blog approve SLUG        # 再检查一遍，放到网站目录
python3 -m aftd blog drop SLUG --why "…"
python3 -m aftd blog tweets              # top 结果还没发的推文，附打开 X 的链接
python3 -m aftd blog tweeted SLUG        # 发过了：从列表里去掉
python3 -m aftd blog draft --days 7      # 手动起草（平时由 explain 步骤做）
```
