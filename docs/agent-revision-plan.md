# Agent 修订计划：研究级选题 + 长期记忆

> 状态：P0–P3 已实现（2026-10-07，分支 `agent-revision-plan`），P4–P5 待第 7 节拍板。实施说明见第 8 节。

三个目标：

1. **选题达到专业研究水准**：系统提出的问题要像一个研究者会问的问题，而不是教材习题。
2. **长期记忆**：试过、失败过的东西要被记住；同一个命题（哪怕换了名字、换了写法）不该被反复尝试。
3. **参考 rethlas-osv**，但要覆盖得更多（见第 4 节）。

注：在 AFTD 里"提问题"的是 **Proposer**（加上 scout 的 `proposed` 条目、以及每日 Claude Code
第一遍里的 `original` 命题），Prover 只负责证。所以目标 1 主要改 Proposer / Manager / scout；
但 Prover 的"研究能力"（先想清楚数学再写 Lean）也放在 2.6 里一起处理。

---

## 1. 现状诊断

### 1.1 选题为什么停在教材水平

| 现象 | 位置 | 后果 |
|---|---|---|
| "有意思"的标准是 *a theorem someone would teach, cite, or need* | [prompts.py](../aftd/agents/prompts.py) `PROPOSER_SYSTEM` 末节 | 教材定理就满足这个标准；`binary_tree_num_leaves_le_pow_height` 这类东西合格 |
| 一次调用要交 `propose_batch`（4）条、"Aim for a batch that is provable in the near term" | [proposer.py](../aftd/agents/proposer.py) `propose()` | 可证性被直接优化，重要性没有；4 条里 3 条是铺路引理很正常 |
| `interest` / `difficulty` / `rationale` 都是 Proposer **自评** | proposer 提交 schema | 没有独立的评审；同一个模型给自己打分 |
| Manager triage 只有**否决**标准（重复、平凡、vacuous、不忠实） | [manager.py](../aftd/agents/manager.py) `triage()` | 没有"研究价值"的正向门槛；"不平凡"靠模型肉眼判断，没有机械检查 |
| 新颖性只查 KB + Mathlib（`kb_search` / `mathlib_find_decl`） | tools.py | 不查文献：一条 `original` 可能是 20 年前的已知结果，也可能是一句显然的推论 |
| 没有"问题"这个对象：选题单位直接是一条 Lean 声明 | store.py `nodes` | 动机、已知什么、为什么开放、期望意义、怎么算有进展——这些研究问题的要素无处可放，只剩一行 `rationale` |
| 没有"先试验再猜想" | — | 不会先在小规模情形上算一算、找反例，再决定猜想该怎么陈述 |
| scout 的 `proposed` 每篇最多 2 条，只要求有 `rationale` | scout.py | 同样没有新颖性 / 重要性审查 |

### 1.2 记忆为什么接近于零

| 漏洞 | 位置 | 后果 |
|---|---|---|
| 每次失败只留 `last_error`，**覆盖写**，截断到 3000/6000 字符 | prover.py `_submit`、orchestrator `run_prover` | 第 3 次尝试看不到第 1 次试过的思路；只看到上一次的报错 |
| `events` 里 `attempt` 只记 `ok/reason/turns/elapsed` | orchestrator `run_prover` | 试了什么策略、卡在哪一步、用了哪些引理，全部丢失 |
| 拆分后 `attempts=0` 重置 | orchestrator `run_manager_decompose` | 节点"失败过多少次"的历史被清零 |
| `store.search`（即 `kb_search`）**过滤掉 rejected** | [store.py:385](../aftd/kb/store.py#L385) | Proposer / Manager 搜不到被退役、被拒的命题 |
| `name_taken` **不算 rejected** | [store.py:489](../aftd/kb/store.py#L489) | 退役的命题可以**原名原样**再提交一次 |
| 去重只按名字；没有命题级的去重 | knowledge_base.py `add_declaration` | 同一命题换个名字、换个绑定变量名，就是"新"命题 |
| Proposer 的 prompt 只给 proved + 当前 open frontier | orchestrator `run_proposer` | 失败史完全不可见 |
| daily 的 `tried` 只在一次运行内有效 | daily.py | 跨天不记得 |
| 每日 Claude Code 两遍（`aftd add`）同样看不到失败史 | scripts/daily_claude_*.md | 最强的那个"研究员"也在重复劳动 |

已有的一个好先例：open problem 条目上的 `report_unformalizable` / `formalize_tries`——"两次都没留下
主命题就不再尝试"。新的记忆系统就是把这个思路推广到所有命题、所有 agent。

---

## 2. 设计

### 2.1 总体：在 DAG 之上加两层

```
            ┌────────────────────────────────────────────┐
  新增 ───▶ │ Research Agenda：研究问题（question）        │  动机 / 已知 / 新颖性证据 / 评审分 / 进展判据
            └──────────────┬─────────────────────────────┘
                           │ 1 个问题 → 若干节点（主命题 + 部分结果 + 引理）
            ┌──────────────▼─────────────────────────────┐
  现有      │ DAG：一条 Lean 声明 = 一个节点               │
            └──────────────┬─────────────────────────────┘
                           │ 每次尝试、每次拒绝、每次退役
            ┌──────────────▼─────────────────────────────┐
  新增 ───▶ │ Memory：尝试记录 + 命题指纹 + 失败结论 + 经验  │  所有写入口（agent、aftd add、Claude Code）共用
            └────────────────────────────────────────────┘
```

原则不变：**调度器和关卡是确定性的，模型只提供判断**。记忆的"拦截"是机械规则，不是请模型
"注意别重复"。

### 2.2 长期记忆（目标 2）

#### 2.2.1 存什么：三张新表

```sql
-- 每一次尝试（证明、拆分、形式化、triage 判决），不覆盖
attempts(
  id, ts, node_id, fingerprint, agent, model, effort,
  kind,            -- prove | decompose | formalize | triage | propose
  outcome,         -- proved | failed | decomposed | problem | rejected | timeout | infra_error
  failure_class,   -- 见 2.2.3
  approach,        -- 结构化摘要：策略、关键引理、卡住的那一步（≤ 1500 字）
  error_excerpt,   -- Lean 最后报错的关键部分
  lemmas_wanted,   -- JSON：请求过但不存在的引理
  cost_usd, turns, transcript_path
)

-- 命题层面的结论：这条数学陈述（不管叫什么名字）现在是什么状态
statement_memory(
  fingerprint PRIMARY KEY,
  canonical,       -- 规范化后的 Lean 类型（见 2.2.2）
  informal, topic, names,          -- 曾经用过的所有名字
  verdict,         -- disproved | out_of_reach | unformalizable | trivial | duplicate_of | vacuous | ill_formed
  evidence,        -- 反例 / 反命题节点名 / 缺什么基础设施 / 重复的是谁
  attempts_total, cost_total,
  kb_size_at_verdict,              -- 下结论时已证节点数，用于"知识库长大后可重试"
  retry_after,     -- 冷却到期时间（NULL = 永不自动重试）
  retry_condition  -- 文字 + 机器可查的条件，见 2.2.4
)

-- 提炼出的经验（语义记忆），只存有证据支撑的
lessons(id, topic, scope, text, evidence_node_ids, created_at, uses, last_used)
```

`attempts` 是情景记忆（发生了什么），`statement_memory` 是结论（这条还要不要试），`lessons` 是
可迁移的经验（"在这个 topic 里，X 这个 Mathlib 引理是关键""这类计数论证 `omega` 处理不了，要先
`zify`"）。

#### 2.2.2 怎么认出"同一个命题"：分层指纹

换名字、换绑定变量名、换写法都要认得出来。按从便宜到贵的顺序：

1. **文本规范化**（纯 Python，在 [source.py](../aftd/lean/source.py) 里）：去掉声明名、docstring、
   空白；绑定变量按出现顺序 α-重命名。挡掉"原样重提"和"换个名字重提"。
2. **elaborate 后的类型**（REPL）：`#check` 出声明的类型，`set_option pp.all true` 打印，再做
   α-规范化后取 hash。挡掉记号差异（`a ∣ b` 和 `Dvd.dvd a b`、隐式参数写法不同等）。
   复用现有常驻 REPL，每次几十毫秒。
3. **语义近邻 + Lean 互推**：用 informal 文本和类型做相似度检索（先用 BM25；后续可加 embedding），
   取 top-k 候选，交给**已有的** `roundtrip_lean_probe`（defeq 层 + 带对照组的搜索层）判互推。
   互推成立 = 同一个命题，这是机器判定。
4. 第 3 层判不了的近似重复，交给 Manager triage，同时把候选**和它们的失败史**一起给 Manager。

前两层是精确 hash，第 3 层是机器证明的等价，只有第 4 层依赖模型判断。

#### 2.2.3 失败分类

不同的失败，"还该不该试"完全不同，所以必须分类：

| failure_class | 来源 | 默认处置 |
|---|---|---|
| `disproved` | Prover `report_problem: false` 且反命题**被 Lean 证出** | 永不重试原命题；反命题入库，本身就是一条结果 |
| `false_claimed` | 报告为假，但反命题没证出 | 不自动重试；进 Claude Code 第二遍的"待核实"清单 |
| `vacuous` / `ill_formed` | Prover 报告或 triage | 永不重试；记录哪里出了问题，供 Proposer 改写 |
| `trivial` / `duplicate_of` | triage、或 2.3.4 的自动化探针 | 永不重试；`duplicate_of` 记录对象 |
| `unformalizable` | `report_unformalizable` | 缺的基础设施（某个定义、某个 Mathlib 理论）被补上后才能重试 |
| `out_of_reach` | 拆分预算用尽后退役 | 冷却；满足 2.2.4 的条件后才能重试 |
| `budget` | 一次尝试用完轮数，没有结论 | 不算失败结论，只记一条 `attempts` |
| `infra_error` | 网络 / REPL 崩溃 / offline build 不一致 | 不计入失败次数 |

#### 2.2.4 机械拦截和重试条件

拦截放在 `KnowledgeBase.add_declaration`（它已经是唯一写入口），所以 agent、`aftd add`、
Claude Code 都会被拦，**在任何模型调用之前**：

```
新命题 → 指纹 1/2 层命中 statement_memory？
   ├─ verdict ∈ {disproved, vacuous, ill_formed, trivial, duplicate_of}  → 拒，附原因和证据
   ├─ verdict ∈ {out_of_reach, unformalizable}
   │     ├─ 重试条件满足 → 放行，标 meta.retry_of = <fingerprint>，附上全部失败史
   │     └─ 不满足       → 拒，附"上次在哪里失败、要满足什么才能重试"
   └─ 未命中 → 指纹 3 层（近邻 + 互推）→ 命中同上；未命中 → 照常往下走
```

`out_of_reach` 的重试条件（任一即可，机器可查）：

* 自下结论以来，**直接相关**的新节点被证出（与该命题共享常量、或是 Prover 当时请求过的
  `lemmas_wanted` 之一）；
* 换了更强的 prover 配置（模型或 effort 提高，例如交给 Claude Code 第二遍）；
* 维护者手动 `aftd memory unblock <fp>`；
* 冷却到期（默认 30 天）**且**知识库已证节点数增长超过 X%。

重试本身也写进 `attempts`。同一条命题累计重试 N 次（默认 2）仍失败，冷却时间翻倍。

#### 2.2.5 记忆怎么进 prompt

| 谁 | 看到什么 |
|---|---|
| **Prover** | 不再只有 `last_error`：这条命题**所有**过往尝试的 `approach` 摘要（最近的给全文，更早的给一行），已经被证明走不通的路线列成"不要再试"清单，以及本 topic 的相关 `lessons` |
| **Proposer** | 新 section"本 topic 里试过并失败的命题"：按 topic 和与当前 frontier 的相似度取 top-k，每条附 verdict + 一句原因。明确规则：要提一条相近的命题，必须在 `rationale` 里说明它和失败的那条**有什么不同**，以及为什么现在能成 |
| **Manager**（拆分） | 这个节点的完整拆分史：之前拆成了什么、哪些子引理失败了、为什么 |
| **Manager**（triage） | 每条候选的近邻里有失败史的，附上 |
| **Claude Code 两遍** | `logs/daily-<日>.md` 里加"记忆"一节；`aftd memory search` 命令可直接查 |

新工具：`memory_search(query, topic?, verdict?)`，所有 agent 都能用；`kb_search` 增加
`include_failed` 参数（默认 false 保持现状，Proposer 的 survey 阶段提示它设为 true）。

#### 2.2.6 记录 approach：让 Prover 自己写

尝试结束时用便宜模型总结记录太贵，也会失真。改为：Prover 的三个终止工具（`submit_proof`
失败返回时、`request_decomposition`、`report_problem`）都加一个必填字段 `approach`
（试了什么、卡在哪一步、哪些路线已排除）；轮数用完、没有调用终止工具时，base loop 在最后一轮
强制要求一次 `record_attempt`（现有的 `warn_at` 机制已经在提醒预算，这里是顺手加一个出口）。

#### 2.2.7 经验提炼（lessons）

每周（随 weekly 报告一起）跑一次：从本周的 `attempts` 里，把"失败 → 后来成功"的配对找出来，
让模型提炼成一条 lesson，**必须引用证据节点**；没有证据节点的 lesson 不收。lesson 有
`uses / last_used`，长期不被检索的自动降权。这是对 rethlas 式经验记忆的保守版本：只记有
Lean 证据的经验，不记模型的感想。

#### 2.2.8 回填

现有数据库里能回填的：`status='rejected'` 的节点（`last_error` 里有原因）→ `statement_memory`；
`events` 里的 `attempt` / `node_rejected` / `node_parked` / `decompose` → `attempts`（`approach` 为空）；
open problem 条目上的 `formalize_tries` / `report_unformalizable` → `unformalizable`。
`aftd memory backfill` 一次性跑，可重复执行。

### 2.3 研究级选题（目标 1）

#### 2.3.1 新对象：研究问题（question）

Proposer 先提**问题**，再把问题落成 Lean 节点。一个 question 记录：

| 字段 | 内容 |
|---|---|
| `title`, `statement` | 问题本身（自然语言，精确） |
| `motivation` | 为什么有人会关心：它回答了什么、解锁了什么、和哪条已知结果对照 |
| `known` | 已知什么（引用文献、KB 节点）；**最接近的已知结果是哪条，差在哪里** |
| `move` | 研究动作类型（见 2.3.2） |
| `novelty_evidence` | 搜了什么（文献、Mathlib、KB、记忆）、搜到了什么、为什么仍然是新的 |
| `evidence` | 小规模计算 / 反例搜索的结果（见 2.3.3） |
| `success_criteria` | 什么算解决、什么算有意义的部分进展 |
| `kill_criteria` | 什么情况下放弃（比如：小情形就出现反例） |
| `review` | 2.3.5 的评审分和意见 |
| `status` | `candidate → vetted → active → settled / abandoned` |

open problem 清单（scout）里的条目可以直接升级成 question，两者共用一套审查。

#### 2.3.2 研究动作：告诉模型"研究者怎么提问题"

把"推广、逆命题、桥"扩充成一份明确的动作清单，每种动作配一个判断"是否平凡"的要点，写进
Proposer 的 system prompt：

* **去掉/削弱假设**：哪个假设是证明真正用到的？去掉后结论还成立吗？（要点：先找到用到它的那一步）
* **紧性**：已知上界，下界是多少？构造达到界的例子，或证明界不能改进。
* **刻画**：单向蕴含 → 充要条件；"存在"→"恰好是哪些"。
* **定量化**：存在性 → 显式界；渐近 → 带常数。
* **跨领域的桥**：KB 里两个分别发展的 topic，能否用一边的工具证另一边的结论。
* **由数据提出猜想**：对小参数做计算，观察规律，再提猜想（配合 2.3.3）。
* **开放问题的部分结果**：小情形、特例、单向（现有机制）。
* **反例与边界**：已知定理的假设能不能再弱，找出最弱情形下的反例。

#### 2.3.3 先试验，再猜想

给 Proposer 一个 `experiment` 工具：在 Lean 的可计算镜像上 `#eval` / `decide` 小情形，或在
沙箱 Python 里跑枚举（限时、无网络）。用途：

* 提猜想之前先在 n ≤ k 上验证，**小情形就假的猜想不进库**（直接记进记忆，`disproved` 类，
  附反例）；
* 用数据决定陈述的精确形式（界的常数、哪些情形是例外）；
* 把验证过的小情形直接作为 `partial` 节点提交，给 Prover 一级台阶。

#### 2.3.4 机械的"平凡"探针

候选命题通过 elaboration 后，先在 REPL 里用固定的自动化组合限时（例如 10 秒）试一次：
`exact?`、`aesop`、`omega`、`decide`、`simp_all`、`linarith`、`positivity`。

* 被直接证掉的：不是研究问题。如果它有用（作为别的命题的引理），降级为 `lemma` 并顺手入库为
  proved；否则记进记忆 `trivial`，拒。
* `exact?` 找到 Mathlib 的现成引理：记进记忆 `duplicate_of: <Mathlib 名>`，拒。

这和 triage 里"trivially true"的判断互补：机器能判的就不问模型（与现有往返验证里 Lean 互推
探针的思路一致）。

#### 2.3.5 独立评审（referee）

新增一个 **Referee** 角色，与 Proposer 用不同的模型配置（至少不同的 system prompt 和不同的
上下文；能用不同模型更好），**看不到 Proposer 的自评分**。按研究审稿的标准给每个 question 打分：

| 维度 | 问的是 |
|---|---|
| significance | 解决了它，领域里谁会在意？会被引用吗？ |
| novelty | 根据 `novelty_evidence` 和它自己的检索，是已知的吗？是已知结果的显然推论吗？ |
| non-triviality | 证明需要一个想法吗，还是展开定义？（参考 2.3.4 的探针结果） |
| tractability | 在当前 Mathlib + KB 上，有现实的路径吗？ |
| precision | 问题陈述是否精确到可以被证伪 |
| connection | 和 KB 已有内容、open problem 清单的联系 |

Referee 也必须用工具：自己跑 `paper_search` / 文献检索（2.3.6）/ `memory_search`，不允许凭
记忆判新颖性。输出 accept / revise（附具体修改意见，回给 Proposer 一轮）/ reject。

调度时按 `significance × novelty × tractability` 排序，加一个多样性约束（同一 move、同一
topic 不连续占满）。

#### 2.3.6 文献新颖性检索

现在新颖性只查 KB + Mathlib。加一个 `literature_search` 工具，优先用**定理级**检索（按 informal
陈述查 arXiv 里的定理陈述，见 4.2 的 Matlas），后备是 arXiv API（已经在用）+ Semantic Scholar /
OpenAlex 的摘要级搜索，返回定理 / 标题、摘要、相关度；
需要时 `paper_fetch` 全文进语料库。结果缓存进语料库，避免重复请求。Proposer 和 Referee 共用。

#### 2.3.7 用历史结果校准

记住哪些问题最后有产出（被证出、被引用到其他节点、上了周报），哪些被拒或放弃。每次 Proposer
调用，从本 topic 的历史里各取 2 条"好问题"和"被拒问题"（附被拒原因）作为 few-shot 例子。
这比在 prompt 里写抽象标准更能校准"什么算有意义"。

#### 2.3.8 调整预算与配比

* `propose_batch` 的含义从"4 条声明"改为"1–2 个 question + 其下的节点"；
* 每轮保留的 question 数量有上限（`agenda_active_max`），避免问题多、进展浅；
* 课程表覆盖度驱动（`deficit / (1 + open)`）保留给基础建设（定义、教材定理），question
  另有自己的预算份额（例如 `research_share = 0.5`），两者并行。否则覆盖度指标会把系统拉回
  "补教材"。

### 2.4 Prover 的研究能力（Prover 自己的部分）

* **先写非形式证明再写 Lean**：难节点（`difficulty ≥ medium` 或已失败过一次）先产出一段
  informal proof sketch，列出用到的事实；每个事实先用 `exact?` / `mathlib_find_decl` 落到具体
  引理名或标记为"缺失"。缺失的那些就是 `request_decomposition` 的输入，拆分因此有据可依。
* **读记忆**：见 2.2.5，"已排除的路线"清单。
* **证伪也是成果**：`report_problem: false` 时要求同时给出反命题的 Lean 陈述，调度器自动把
  反命题作为新节点送去证；证出来就是 `disproved`。

---

## 3. 代码改动清单（按模块）

| 模块 | 改动 |
|---|---|
| `kb/store.py` | 三张新表 + migration；`search(..., include_failed=False)`；`name_taken` 对 rejected 也生效（或由记忆拦截取代） |
| `kb/memory.py`（新） | 指纹计算（1/2 层）、近邻检索（3 层）、`check(statement) -> Verdict`、重试条件、回填 |
| `lean/source.py` | 文本规范化 + α-重命名 |
| `lean/env.py` | 取 elaborated 类型（`pp.all`）、平凡探针、`experiment` 的 `#eval` 入口 |
| `kb/knowledge_base.py` | `add_declaration` 里接入记忆拦截；`reject()` 写 `statement_memory`；`prover_context` 用完整尝试史替换 `last_error` |
| `kb/agenda.py`（新） | question 表、状态机、调度排序 |
| `agents/prover.py` | 终止工具加 `approach`；`report_problem: false` 带反命题 |
| `agents/base.py` | 轮数用完时强制 `record_attempt` |
| `agents/proposer.py` | 先提 question 再落节点；`experiment`、`literature_search`、`memory_search` 工具；失败史 section；few-shot 校准 |
| `agents/referee.py`（新） | 评审角色 |
| `agents/manager.py` | 拆分时给完整拆分史；triage 时给近邻失败史 |
| `agents/prompts.py` | 研究动作清单、新的"有意义"标准、记忆使用规则、`REFEREE_SYSTEM` |
| `search/literature.py` | Semantic Scholar / OpenAlex 检索 + 缓存 |
| `orchestrator.py` / `daily.py` | question 的预算份额与调度；每次尝试写 `attempts`；daily 报告加"记忆"一节 |
| `cli.py` | `aftd memory search / show / unblock / backfill`、`aftd agenda ...` |
| `scripts/daily_claude_*.md` | 告诉 Claude Code 先查 `aftd memory search` |
| `config.py` | `memory_*`、`agenda_*`、`referee` 模型配置、`research_share` |
| `tests/` | 每个新机制一个独立脚本（沿用现有风格，秒级、不需要 API key） |

---

## 4. 参考 rethlas-osv

### 4.1 它是什么

* **Rethlas**（北大 FrenzyMath，[github.com/frenzymath/Rethlas](https://github.com/frenzymath/Rethlas)，
  论文 [arXiv:2604.03789](https://arxiv.org/abs/2604.03789)、[arXiv:2605.25259](https://arxiv.org/abs/2605.25259)）：
  跑在 Codex CLI 上的**自然语言**猜想证明 / 证伪系统。生成 agent 由一份 `AGENTS.md` 加 10 个
  skill 驱动（toy examples、counterexamples、文献搜索、子目标拆分、递归证明、`identify-key-failures`、
  `query-memory` 等），没有固定流水线；验证 agent 是另一个 LLM，做非形式审查。Lean 形式化是
  另一个系统 Archon 的事。
* **Rethlas-OSV**（Shurui Liu 的 macOS 应用，[release osv-v0.5.1](https://github.com/srliu3264/Rethlas/releases/tag/osv-v0.5.1)）：
  OSV = **One-Sided Verification**。用确定性的 Python 编排器把 Rethlas 包起来：生成 → 审计过的
  审查 → 修改；审查只能拒或要求修改，最好的结果是 `READY_FOR_HUMAN`，**从不认证正确**。
  OSV 源码未公开，以下 OSV 细节来自发布包里的字符串，置信度较低。

### 4.2 直接借用的设计

| rethlas 的做法 | 在本计划里落到哪 |
|---|---|
| 记忆分**频道**（`toy_examples`、`counterexamples`、`failed_paths`、`subgoals`、`proof_steps`、`big_decisions`……），只追加不覆盖 | `attempts` 表加 `channel` 维度；反例、小情形计算结果作为独立记录存（2.2.1、2.3.3） |
| "Failed paths are mandatory memory artifacts"：分支死掉时必须记录**具体原因和证据** | Prover 终止工具的必填 `approach` 字段（2.2.6） |
| `identify-key-failures`：一轮失败后产出 `stuck_points`、`common_failures`、`implications_for_next_plans`，再交回给拆分 | 拆分前先汇总该节点所有尝试的 `stuck_points`，作为 Manager 拆分的输入（2.2.5） |
| 每个子目标计划必须说明"**它避开了之前哪些失败或反例**" | `request_decomposition`、重试放行、Proposer 提出与历史失败相近的命题时，都必须填 `avoids` 字段，指向具体的 `attempts` 记录；机械检查非空且引用存在 |
| 多份"实质不同"的计划并行（每个计划一个子 agent） | Manager 拆分时可产出 2 个备选方案，第一个失败后直接切到第二个，而不是再拆一次（作为 P5 的可选项） |
| 卡住时立即 `construct-counterexamples` | `experiment` 工具 + Prover 的"证伪也是成果"（2.3.3、2.4） |
| **定理级**文献检索（Matlas：对 arXiv 里约 1000 万条定理陈述做 embedding 检索，接口 `leansearch.net/thm/search`），并且要求读证明、展开论文自己的定义 | `literature_search` 优先接定理级检索，摘要级检索作后备（2.3.6）；新颖性证据要落到具体定理 |
| 生成者不能自己宣布"已验证"，由编排器决定 | AFTD 已经做到（Lean 是唯一裁判）；推广到选题：Proposer 的自评分不进排序，只用 Referee 的 |
| OSV 的审计式审查：提出问题 → 去重 → **逐条尝试反驳指控**、找局部修复 → 审计反馈文本是否有据 → 确定性 gate | Referee 的意见不能直接一票否决：reject 必须附一条"确认的阻断性理由"，由第二个调用独立复核；理由站不住的，降为 revise（2.3.5） |
| 搜索关闭的"自己深想"回合与开启搜索的回合交替 | Proposer 先做一轮无工具的"提问题"头脑风暴，再进入工具回合核查（防止被检索结果牵着走，只会改写已有结果） |

### 4.3 AFTD 要多考虑的地方

rethlas 的设定是"人给一个精确的问题，系统去攻"。AFTD 是长期无人值守、**自己出题**、每天多条
写入路径的系统，所以下面几处 rethlas 没有、AFTD 必须做：

1. **自己出题，所以要判重要性和新颖性。** rethlas 的论文和 OSV 都明说问题由人类专家提出，
   OSV 也写明"不判断新颖性和重要性"。这正是目标 1 的核心，所以 2.3 的 question 层、Referee、
   平凡探针、校准都是 rethlas 没有的。
2. **跨问题的长期记忆。** rethlas 的记忆按问题隔离（`memory/{problem_id}/`），不跨问题共享。
   AFTD 的失败要在全库范围内、跨 topic、跨天、跨 agent 起作用。
3. **命题级去重，并且机械执行。** rethlas 的检索是对 JSON 做 BM25，没有规范化或指纹；"重试前先
   查失败记录"只是 prompt 里的一句话。AFTD 用分层指纹加 Lean 互推，在写入口拦截（2.2.2、2.2.4）。
4. **失败结论可以由机器支撑。** rethlas 的"反例"是模型的非形式论证；AFTD 里 `disproved` 要求
   反命题被 Lean 证出，`trivial` 由自动化探针判定。记忆里的结论比 rethlas 可靠一个等级，所以可以
   直接用来拦截，而不只是作为参考。
5. **记忆要能失效。** Danus（同组后续工作，[arXiv:2607.06447](https://arxiv.org/abs/2607.06447)）用
   事实图，撤销一个事实时连带撤销它的下游。AFTD 的对应问题是：知识库长大以后，"够不着"的命题
   可能变得可证，所以 `out_of_reach` 必须带重试条件，而且条件绑定在 DAG 的增长上（2.2.4）。
6. **多写入路径。** agent、`aftd add`、每日 Claude Code 两遍都会写知识库，拦截必须放在
   `KnowledgeBase` 这个唯一写入口，而不是某个 agent 的 prompt 里。

---

## 5. 分阶段落地

每个阶段单独可合并、单独有测试，前一阶段不依赖后一阶段。

| 阶段 | 内容 | 验收 |
|---|---|---|
| **P0 记录** | `attempts` 表；所有尝试都写；Prover 的 `approach` 字段；回填 | 跑一天 daily，每次尝试都有记录；回填后旧的 rejected 节点都在 `statement_memory` 里 |
| **P1 拦截** | 指纹 1/2 层 + `add_declaration` 拦截 + 失败分类 + 重试条件；修 `name_taken` | 测试：原样重提、换名重提、换绑定变量名重提、换记号重提都被拒；满足重试条件的放行 |
| **P2 进 prompt** | Prover 看完整尝试史；Proposer 看失败史；Manager 看拆分史；`memory_search` 工具 | 人工抽查 prompt；统计"与历史失败近似的新提案"比例下降 |
| **P3 平凡探针 + 实验** | 2.3.4 + 2.3.3 | 测试：一组已知平凡命题被探针挡掉；小情形为假的猜想被挡掉 |
| **P4 question 层 + Referee + 文献检索** | 2.3.1、2.3.5、2.3.6、2.3.8 | 见第 6 节指标 |
| **P5 指纹第 3 层 + lessons + 校准** | 2.2.2(3)、2.2.7、2.3.7 | 近似重复的召回率；lesson 被检索使用的比例 |

建议顺序是先 P0–P2（记忆），因为它不改变选题行为、风险低，并且给 P4 的评估提供数据。

---

## 6. 怎么判断改好了

| 指标 | 现在怎么量 | 目标方向 |
|---|---|---|
| 重复尝试率：新提案中与历史失败等价/近似的比例 | P0 之后可量 | ↓ 接近 0（等价的应为 0） |
| 每条 proved 非平凡定理的成本 | `usage` + 平凡探针 | ↓ |
| 被平凡探针挡掉的提案比例 | P3 之后可量 | 先 ↑（暴露问题），再随校准 ↓ |
| Referee 分数分布、accept 率 | P4 | 跟踪 |
| **人工盲评**：每周随机 10 条新 question，由领域研究者按"会不会出现在一篇论文的 open questions 里"打 1–5 分 | 需要人 | ↑；这是目标 1 唯一可信的终极指标 |
| 周报里"值得一提的结果"条数 | weekly | ↑ |

---

## 7. 需要你拍板的问题

1. **Referee 用什么模型？** 用和 Proposer 不同家族的模型（比如 Proposer 用 Claude、Referee 用
   Gemini）能减少同源偏差，但多一个 provider 的成本和依赖。
2. **外部文献 API**：定理级检索（rethlas 用的 `leansearch.net/thm/search`）是否可以用、是否稳定？
   摘要级的 Semantic Scholar / OpenAlex 作为后备是否可以（有速率限制；Semantic Scholar 建议申请 key）？
3. **平凡命题怎么处理**：直接丢，还是作为 proved 的 `lemma` 入库（它们对后续证明可能有用，但会
   稀释知识库）？
4. **重试策略的默认值**：冷却 30 天、知识库增长阈值、最多重试次数——要不要更激进或更保守？
5. **研究份额** `research_share`：question 和"补基础"之间怎么分预算？
6. **Claude Code 的两遍是否也受记忆拦截约束**（建议是：拦截一致，但允许 `--override-memory` 并记录理由）。

---

## 8. 实施状态（2026-10-07）

**记忆是第一手资料，是知识库的超集。** 网站上的知识库只有成功的结果；记忆里还有失败、每次尝试的
思路和最后一版候选证明、实验（小情形计算）的代码与输出、被拒命题的结论和证据，以及每次尝试对应的
原始工具调用轨迹（`events` 表里的行号区间，不复制）。`memory_search` / `aftd memory search` 同时
查结论、尝试（含成功的）和实验。

### 已实现

| 阶段 | 内容 | 位置 |
|---|---|---|
| P0 | `attempts`、`statement_memory` 两张表；Prover / Manager / `aftd add` 的每次尝试都写（成功也写），含 `approach`、`stuck_at`、`ruled_out`、`lemmas_wanted`、最后一版候选证明、事件区间、成本；轮数用完时 base loop 强制一次 `record_attempt`；`aftd memory backfill` | `kb/store.py`、`kb/memory.py`、`agents/base.py`、`agents/prover.py`、`orchestrator.py`、`cli.py` |
| P1 | 指纹 1 层（文本规范化 + α-重命名）、2 层（`pp.all` 后的类型）；`add_declaration` 拦截（含与在库节点的命题级去重）；失败分类；重试条件（相关引理被证出 / 更强的 prover / 冷却期满且增长 / 手动 unblock，重试 N 次后冷却翻倍）；`name_taken` 对 rejected 生效 | `lean/source.py`、`lean/env.py`、`kb/knowledge_base.py`、`kb/memory.py` |
| P2 | Prover 看完整尝试史和"已排除路线"；Proposer 看本 topic 的失败和最近实验，接近历史失败的提案必须填 `avoids` 并点名（机械检查）；Manager 拆分时看拆分史、triage 时看近邻失败，拒绝时给 `verdict`；`memory_search` 工具；`kb_search(include_failed)`；daily 报告"Memory"一节；Claude Code 两遍的说明 | `agents/*.py`、`daily.py`、`scripts/daily_claude_*.md` |
| P3 | 平凡探针（heartbeat 限制，避免超时重启 REPL）；`experiment` 工具（结果入记忆）；`record_counterexample`（反命题由签名构造，Lean 验证后记 `disproved`）；Prover 报 false 时的 `refutation` 和自动排队的反命题 | `lean/env.py`、`agents/tools.py`、`agents/proposer.py`、`kb/knowledge_base.py` |
| 2.3.2 | 研究动作清单写进 Proposer 的 system prompt | `agents/prompts.py` |
| 2.3.2' | **选题沿明确维度变化（按维护者意见）**：每条 `original` 定理必须给出 `baseline`（知识库节点 / Mathlib 名 / 文献定理）、`axis`（新的建模假设、新的场景、更强的结果、逆命题/刻画、定量化、紧性、桥、边界）和 `delta`（具体改了什么）。基线在 Lean 里时机械检查：基线能直接推出的"新问题"按推论拒；声称更强却被基线推出的按"不更强"拒；新命题能推出基线则标"已验证更强"；判不了的放行并标给 triage | `kb/questions.py`、`lean/env.py`（`implies`）、`agents/proposer.py`、`cli.py` |
| 2.3.5（部分） | **先评选、后形式化（按维护者意见）**：Proposer 先用 `pitch_questions` 用文字提 `question_candidates`（默认 4）条 `original` 问题（问题陈述、`baseline`/`axis`/`delta`、`rationale`、可选的证明思路和小情形结果），不写 Lean。零成本检查（三字段、基线存在、名字没被占、近似历史失败需 `avoids`）之后，独立的 Referee 一次调用并排打分（significance、novelty、depth、tractability，1–5），看不到 Proposer 自填的 `interest`/`difficulty`，能看到本 topic 已有结果、记忆里的失败和以前的评审。加权几何平均合成，任一维为 1 即否决；轴标错 ×0.85，同一基线的第二条 ×0.85。前 `question_keep`（默认 2）条且 ≥ `question_min_score`（2.8）的获批；**只有获批的问题才能形式化**——`submit_statements` 拒收未获批的 `original` 定理，轴字段以获批时的为准，表述与获批问题词面重合度过低的按"换了问题"拒；Lean 的基线推出探针、平凡探针、往返验证照旧在形式化之后做。只为落选题服务的 lemma 一并丢弃。落选、获批入库、获批后被知识库拒、获批但没形式化完，四种结局都进记忆（`attempts.kind = question`），下次 Proposer 和 Referee 都看得到。同一次调用内可按评语改了再提，评审轮数有上限；Referee 调用失败时前几条按顺序获批并标给 triage。Referee 模型 `referee`（默认用 verifier 的）。第一版（形式化之后再打分）的试跑：两个 topic 共 $0.84，否决 4 条明显平凡的、收 2 条，但 Proposer 把轮数花在形式化全部候选上，只交了一次，"按评语修改"没发生——这是改成先评选的原因。先评选版的试跑（$1.03）：algebraic_complexity 2 题获批，形式化 5 次 `check_statement` + 1 次提交，2 题 + 2 个引理一次全过往返；social_choice 首轮 4 条全未过线，按评语改了再提，中位投票者定理 2.55→3.00 获批（修改回路第一次真正发生），但第 42 轮才获批，形式化到第 55 轮因辅助引理命名被拒而没进库。两处随之修改：(1) 过了约 1/3 轮数还没提问题，调研类工具的每个结果后面都附提醒（两次试跑都是第 38 轮才提）；(2) Referee 认定问题本身就是已知定理时填 `known_theorem`，一律不批，并提示改按 `literature` 带出处提交——中位投票者定理就是 Black 1948，不该占 original 名额。第四次试跑（$1.05）：social_choice 第 21 轮就提问题，中位投票者定理被认作已知定理、改按 literature（Black 1948）入库；第二轮获批 `droop_monroe_satisfies_droop_pjr_plus_general`（3.48：sig 4 nov 4 dep 4 tra 2），去掉 (k+1)∣n，对应 arXiv:2508.00811 表 1 的开放问题，Lean 验证比基线强——第一条研究级的题。algebraic_complexity 0 条：5 条被认作已知定理（Frobenius–König、Schwartz 1980 原式等），其余 ≤ 2.30，评审轮数用完即结束，已知定理没机会进库。随后又改两处（未再试跑）：认出已知定理时`pitch_questions` 不结束调用、提示按 literature 提交；提醒后再过 6 次工具调用仍未提问题，调研类工具关闭直到提问题。第五次试跑（只跑 algebraic_complexity，$0.79）：两次提醒后第 23 轮就提问题，关闭机制没用上；3 轮共 12 条候选，0 条获批——8 条被认作已知定理（Minc、Valiant、Alon 1999、DeMillo–Lipton、BCS Prop. 14.1），其余 ≤ 1.76 被否决；调用没有结束，Proposer 把其中4 条按 literature 带出处入库，一次全过往返。这个 topic 上便宜模型提不出新问题，系统现在如实这么说，并把力气转到形式化已知结果上 | `agents/referee.py`、`agents/proposer.py`、`kb/questions.py`（`check_pitch`）、`orchestrator.py`、`config.py`、`agents/manager.py` |

### 真实知识库试跑（2026-10-07）

在真实知识库上跑了一遍改过的 agents（模型 `gemini-3.8-flash`，共 $1.49）：Proposer 在
`algebraic_complexity`、`social_choice` 各一次，然后对 `graph_matching_num_two_mul_le_card` 证两次
（第一次故意只给 6 轮，看失败路径和强制 debrief）。

* **轴字段机械上生效**：两个 topic 各收 4 条，其中 5 条 `original` 全部带 `baseline`/`axis`/`delta`。
  `matrix3_tensor_rank_not_le_iff_ge_succ`（把 22/23 推广到任意 r）被 Lean 标为"已验证更强"。
* **但问题质量仍然一般**，三类毛病是探针看不见的：
  - 推论但不止用基线：`matrix_permanent_mul_of_char_two`（标 `bridge`）= 基线 + `det_mul`，`implies`
    只给基线一个前提，判 unknown 放行。
  - 轴标错：`condorcet_dimension_le_two_of_le_three`、`is_condorcet_winning_set_mono` 标
    `stronger_result`，其实和基线不可比；探针如实标了"strength unverified"，但没有拒。
  - `original` 却写 `source: "folklore"`，自相矛盾。
  下一步候选：`stronger_result` 且 unverified 的要求改标其它轴；`implies` 允许把 Mathlib 的
  `simp` 集合 / 基线的直接依赖一起作前提；`provenance.check` 拒 `original` + folklore。
* **记忆生效**：第二次 Prover 的 prompt 里有前两次尝试、"已排除路线"（用 vertex cover 只能得到
  差 2 倍的界）和 `lemmas_wanted`；Manager 两次拆分各加一个引理，第二次的拆分是对的（`iSup_le` +
  单个匹配的界）。
* **修掉的两个问题**：试跑脚本强行证了一个依赖未证的节点，`prover_context` 却把依赖一律写成
  "already proved"，Prover 信了，用未构建的模块，被离线构建拒——现在未证依赖会明确标出；Prover
  prompt 里的 "Previous attempts on this node" 在拆分后归零，和下面的尝试史矛盾，已删（尝试史为准）。
* 试跑新增的 10 个节点（8 个提案 + 2 个拆分引理，全是 `stated`）留在知识库里。

### 记忆召回：按 RLM 的做法读记忆（2026-10-07，第 1、2 步）

记忆只增不减，而它进 prompt 的方式都是固定切片：`history_text` 最近 8 条、`topic_failures_text`
Jaccard 前 8 条、`near()` 只扫最近 500 条、`memory_search` 是 `LIKE` 子串；`events` 里每次运行的
原始轨迹没有任何 agent 读得到。借 Recursive Language Models（github.com/alexzhang13/rlm）的做法：
记忆不贴进 prompt，留在数据库里，由一个 agent 写 Python 去读，只把带引用的答案带回来。

* `agents/recall.py`：`MemoryRecall.ask(question, topic=, node=) -> Recall | None`。`Recaller` 是本包
  普通的 agent（同一个工具循环、轮数上限、审计日志），工具只有 `python` 和 `submit_recall`。REPL 里有
  `sql()`（只读连接 `mode=ro` + `query_only`）、`trail(attempt_id)`（按 `meta.events` 读运行轨迹）、
  `llm_query` / `llm_query_batched`（走 aftd 自己的 `LLM`，计费照常进 `usage`）、`fingerprint()`。
* 机械约束：引用的 `#id` / 指纹必须在库里，否则拒收；`found=true` 却无引用拒收；答案长度上限；
  子调用次数和单次长度有上限；单个 cell 有时限（子调用时间不计）；SQL 有进度中断。
* 代码执行：`import` 白名单，去掉 `open/exec/eval/getattr/...`，执行前用 AST 拒绝 `_` 开头的属性和
  帧/代码对象属性（`gi_frame`、`f_back`、`tb_frame`…）。记忆文本里可能带着 agent 从论文读来的内容，
  这是防它变成代码执行的那道关；但它仍是进程内 `exec`，不是 OS 级沙箱。
* 缓存：`recall_cache` 表，键是（问题, scope），只在 `stamp`（最大 attempt id、最新 verdict 时间、
  已证节点数）不变时复用。
* 为什么不直接用 `rlms` 包：它的 Anthropic client 只计 token 不计钱（`max_budget` 不生效），不走
  `on_usage`；没有 thinking、prompt caching、refusal fallback；结束协议是解析 ```` ```repl ```` 块 +
  `answer["ready"]`，和"agent 必须调工具结束"不一致；依赖 openai / google-genai / portkey / pytest。
  借了它的思路和提示词（"做编排者，不要自己读全文"）。
* 门控 `Memory.check()` 不调用召回，仍是确定性规则。`memory_recall=True`：Prover / Proposer / Manager
  都有 `memory_ask` 工具（`agents/tools.py`），每次 agent 调用最多问 `memory_ask_per_run=3` 次，超过就让它
  用 `memory_search`；prompt 里的记忆文本（`history_text` 等）不变。
* 评测：`scripts/recall_eval.json`（18 题，16 题有已知答案、2 题记忆里什么都没有），
  `scripts/eval_recall.py` 比较"词面"（agent 今天看到的：`memory_search` + topic 失败列表 + `near`）
  和召回。

**评测结果（2026-10-07，gemini-3.8-flash，attempts 239 条、verdict 7 条）**：

| | 词面（今天） | 召回 |
|---|---|---|
| 目标命中（16 题、29 个目标） | 18/29（62%） | 28/29（97%） |
| 记忆里没有的 2 题 | 无法弃答 | 2/2 正确答 found=false |
| 每题 | 0 次模型调用 | 10–20 轮，1–4 分钟，$0.03–0.14 |

* 赢在措辞不同的题上：`infra`（"REPL 重放失败"）0/2 → 2/2，`maxcut`（名字里是 `strong_equilibrium`）
  0/3 → 2/3，`tcount`（问 "non-Clifford gates"）0/4 → 4/4。词面现在不差，主要因为每个 topic 只有几条
  失败，`topic_failures_text` 等于把全部列出来；记忆一大这个优势就没了。
* 第一轮 12 轮上限时 4 题没交答案（不是没找到，是轮数用完），已改成 20 轮、提示"每个 cell 多做几件事"、
  预算用完时再给一次 `submit_recall_now`（拒收过的 `submit_recall` 不占这次机会）；答案上限 4000 →
  6000 字（Catch-Up 那题读全了，因超长 33 字被拒后轮数用完）。上表的召回数是 12 轮跑的 14 题 + 改后重跑的 4 题。
* 模型一次都没用 `llm_query`：现在的规模 SQL 直接读得完。子调用要等记忆大到读不完时才有意义。
* 代价是延迟：Prover 每次尝试前等 1–4 分钟不可接受，所以第 4 步必须靠阈值 + 缓存，或者在后台预先算好。

第 3 步已接上（daily 尚未跑过）：看 `usage` 表里 `recall` / `recall.sub` 的调用频率和花费。第 4 步：在
渲染出来的记忆文本超过阈值时，用召回替换 `history_text` / `topic_failures_text`，Manager triage 的
`near()` 改成 Jaccard 粗筛 + 一次 `llm_query` 判断。

**第 4 步（2026-10-16 做了一部分）。** 到 10-16 为止，daily 的工具记录里 agent 只调过 10 次 `memory_ask`
（`memory_search` 146 次），靠 agent 自己问用不起来。所以改成替它问：daily 的 prove 步一开始，就在后台
（`memory_recall_prefetch_workers`=3 个并发）就当天要**重试**的命题（以前失败过、不归 Claude Code）问
Recaller，按队列顺序取前 `memory_recall_prefetch`=6 条。今天的新命题排在前面先证，答案（每条 1–4 分钟）
有时间回来。答案记成 `events` 里的 `recall/prefetch`，`prover_context` 在 `history_text` 后面加一节；
之后这条命题一有新尝试，答案就算过期。`history_text` 本身没换：它按指纹取本命题的全部尝试，不丢东西；
召回补的是它看不到的那部分，即相关命题上的尝试。`topic_failures_text` 和 Manager 的 `near()` 没改：
daily 里出题已经交给 Claude Code，Proposer 和 triage 基本不跑了。

### 第 7 节问题的暂定默认（可改）

* 问题 3（平凡命题）：`original` 拒；`literature` 直接以已证入库；`lemma` 和挂在 open problem 上的不探测；反命题被自动化证掉则直接入库并判 `disproved`。
* 问题 4（重试）：`memory_cooldown_days=30`、`memory_growth=0.2`、`memory_max_retries=2`，都在 `config.py`。
* 问题 6（Claude Code）：拦截一致；Claude Code 算"更强的 prover"，agents 失败过的 `out_of_reach` / `rejected` / `false_claimed` 对它放行；终局结论需 `--override-memory REASON`，理由记在节点上。

### 未做 / 有意不做

* P4（question 层、Referee、文献检索）和 P5（指纹 3 层、lessons、校准）：依赖第 7 节问题 1、2、5。
* 沙箱 Python 实验：没做。Proposer 读 arXiv 文本，执行模型写的 Python 等于把论文里的提示注入变成代码执行；Lean `#eval` 已经够用于小情形。
* 依赖 Lean 输出的部分（`pp.all` 类型指纹、`exact?` 的 `Try this: [apply] ...` 解析、反命题构造）由 `tests/test_memory_lean.py` 在真 Lean 上测（需要 Lean 项目，约 3 分钟）。离线 `lake build` 关卡在这些新路径上仍只用桩测过。

---

## 9. 对照实验：master 的 agents 对修订版（2026-10-09）

维护者怀疑修订的效果，要求验证后再合并。两边用同一个模型（`gemini-3.8-flash`），各在一份知识库副本和
Lean 目录上跑同样的调用（`/mnt/raid/data/rainwangphy/aftd-ab/`：`driver.py`、`extract_a.py`、两边的
`result*.json` 和日志）。共 $10.33（master $4.36，修订版 $5.97）。

### 先审试跑的产出

* 第 8 节当作"第一条研究级的题"的 `droop_monroe_satisfies_droop_pjr_plus_general`（Referee 3.48）是**假的**：
  在知识库自己的定义下有反例（n=5，m=4，k=3），论文 Proposition 4 原文就是"Droop Monroe … do not
  satisfy Droop-PJR if k+1 does not divide n"（n=21，k=7 的反例）。Proposer 读反了论文，同源的 Referee
  没看出来，"Lean 验证比基线强"只说明去掉了一个前提。
* 试跑获批的 6 条到当天没有一条被证出；algebraic_complexity 获批的几条（积和式分块三角分解、按行展开、
  Schwartz–Zippel 紧性）是教科书结论，之后的试跑又把几乎一样的题认作已知定理，Referee 前后不一致。

### A：选题（6 个 topic，各一次 Proposer 调用）

两边的新节点混在一起、隐去来源后逐条判（定理，不含定义）：

| | master | 修订版 |
|---|---|---|
| 花费 / 用时 | $2.99 / 120 分钟 | $4.34 / 158 分钟 |
| 定理 | 17 | 18 |
| 教科书结论 | 2 | 7 |
| 平凡 / 脚手架引理 | 7 | 3 |
| 形式化近期论文的结果 | 5（含 2610.06228 主定理、Condorcet domain f(9) ≥ 492） | 4（较容易的） |
| 以现成开放问题为目标 | 3（EFX+PO、OP-79 两条） | 0 |
| 自己提出的新问题 | 0 | 4 |

修订版的 4 条新问题：

* `mxs_imp_prop1_subadditive_goods`：2502.02815 只对可加估值证了 MXS ⇒ PROP1，子模情形是它的 Open
  Problem 3（知识库已证），次可加情形论文没有结论。随机 3000 个小实例无反例。四条里最像研究问题，
  而且是从知识库自己的结果往前走一步。
* `hollow_shell_stable_matching_is_cyclic_shift`：论文只说 C_n "at least n" 个稳定匹配，这条说恰好 n 个；
  n ≤ 7 穷举成立。
* `hollow_shell_total_blocking_pairs_sum`：全部 n! 个匹配的阻塞对总数的闭式；n ≤ 7 穷举成立，计数练习。
* `strategic_prophet_two_player_half_robust`：未核实。

master 的 `mxs_fair_imp_eef1_fair_two_agents` 标成"Open Problem 1 的两人情形"，论文原文写明两人情形
已由 Lemma 22 解决——贴错标签的已知结果。

### B：Prover（16 个可证节点，每个至多两次）

| | master | 修订版 |
|---|---|---|
| 证出 | 15/15（全部第一次） | 15/15（全部第一次） |
| 假命题 `..._pjr_plus_general` | Prover 文字里给出反例，节点凭这句话判 rejected | 反命题在 Lean 里证出（n=4，m=3，k=2），判 `disproved` |
| 花费 / 用时 | $1.37 / 89 分钟 | $1.63 / 108 分钟 |

可证队列里的节点都没有失败史，而且全部一次证出，所以**记忆从没起作用的机会，这次测不出它的效果**。

### 结论

* 值得合：反命题必须在 Lean 里证出才算 disproved（master 凭模型一句话就退休一条命题）；original 必须
  沿明确维度提问（4 对 0，其中一条接着知识库自己的结果）。
* 没有证据：记忆对 Prover 的帮助。要测需要一批 agents 第一次证不出的中等难度节点。
* 要修：Referee 不查真假（需要小情形实验和对照原文两道检查，3.48 分的题和它引用的论文直接矛盾）；
  Referee 只管 original，literature 的教科书内容反而更多（7 对 2），A 的花费高约 45%。
* 合并前要测：literature 导入在 `exact?` 判 `duplicate_of` 时被 `_triviality` 拒收（`lean_from` 只对
  `trivial` 放行），可能误拒 EconCSLib/CSLib 一类的导入。
* 样本小：每个 topic 一次，16 个节点。
