# AFTD — Auto-Formalizing Theoretical Domains

用 Lean 4 + Mathlib 自动形式化**理论学科**。三个 agent 围绕一张**定理依赖 DAG** 协作，
持续产出机器验证过的定理。

课程表分两层：**domain → topic**。TCS 是其中一个 domain（24 个 topic），
另外还有 optimization、probability & statistics、logic & foundations、
game theory & economics。加一个新 domain 就是在 `aftd/curriculum.py` 里追加一段数据。

* **Manager** 拥有这张 DAG：审查新命题、把卡住的难定理拆成引理阶梯、维护无环性、
  按覆盖度决定下一轮方向。
* **Proposer** 在指定 domain/topic 下提出新的、有意思的命题（必须先通过 Lean 类型检查）。
* **Prover** 一次只证**一个**节点；证不出来时以结构化的方式上报（`request_decomposition`），
  而不是硬扛或偷偷证一个更弱的东西。

调度器本身**不是 LLM**——做什么、什么时候放弃、什么时候拆分，全部由 DAG 上的确定性规则
决定。agent 只提供判断力（什么值得写、怎么证、怎么拆）。这个分工是长时间自动运行不跑偏的
关键。

---

## 为什么定理很复杂时也不会乱

| 机制 | 作用 |
|---|---|
| **一个节点 = 一条 Lean 声明** | 没有会无限膨胀的大文件；每个工作单元大小可控。 |
| **Prover 的上下文有界** | Prover 只看到目标命题 + 直接依赖的**签名**（不含证明）+ 检索到的 Mathlib 引理。知识库从 10 条长到 1000 条，prompt 大小基本不变。 |
| **`#print axioms` 是唯一裁判** | 只接受 `propext` / `Classical.choice` / `Quot.sound`。这一条同时封死了 `sorry`（`sorryAx`）、`native_decide`（`Lean.ofReduceBool`）和 agent 自己声明的 `axiom`。LLM 说"我证出来了"不算数。 |
| **结构化升级路径** | 卡住不是失败。Prover 调 `request_decomposition` 交出它需要的引理（且已类型检查过）+ 装配计划，Manager 审查后加进 DAG，父节点自动回到队列等子引理证完。 |
| **深度与拆分预算** | `max_depth`、`max_decompositions` 硬上限。拆到头还证不出来就退役该节点，而不是无限递归。 |
| **建边即查环** | `Store.add_edge` 拒绝任何会形成环的边，DAG 永远是 DAG。 |
| **两层覆盖度驱动选题** | 每个 topic 有 `target`；调度器在**激活的 domain 内**按 `deficit / (1 + open)` 选下一个 topic，并对最近用过的 topic 降权。"覆盖所有相关领域"是机械保证的，不是靠祈祷。 |
| **Manager triage** | 新命题定期复审：重复、平凡、真空（vacuous）、与数学不符的直接拒掉。**新定义**尤其重点审——一个错的 `NP` 定义会让下游全部"证明"变得毫无意义。 |
| **定义必须带 sanity 引理** | 提示词强制要求：新定义要附带"确实有对象满足它 / 确实有对象不满足它"的引理；Mathlib 里已有的概念必须直接复用，不许私自重新定义。 |

---

## 架构

```
                    ┌──────────────────────────────┐
                    │  Orchestrator（确定性调度器） │
                    │  选 domain/topic / 选节点 /   │
                    │  管预算                       │
                    └───────┬──────────────┬───────┘
            ready 节点      │              │  frontier 不足 / 定期
                            ▼              ▼
                    ┌──────────┐    ┌────────────┐    ┌──────────┐
                    │  Prover  │    │  Proposer  │    │ Manager  │
                    └────┬─────┘    └─────┬──────┘    └────┬─────┘
      submit_proof │  request_decomposition │ submit_statements │ add_lemma / reject
                   ▼                       ▼                    ▼
                    ┌─────────────────────────────────────────────┐
                    │        KnowledgeBase（唯一写入口）          │
                    │  名字唯一 · 无环 · 未经 Lean 验证不得 proved │
                    └───────┬─────────────────────────┬───────────┘
                            ▼                         ▼
                 ┌────────────────────┐   ┌────────────────────────┐
                 │ SQLite: 节点/边/    │   │ 常驻 Lean REPL          │
                 │ domain/topic/事件/  │   │ import Mathlib 一次 90s │
                 │ token 用量          │   │ 之后每次检查 ~10ms      │
                 └────────────────────┘   └────────────────────────┘
```

### 常驻 REPL 是性能上的关键决策

每次起一个 `lake env lean` 进程去 `import Mathlib` 要 **~57–90 秒**。Prover 的
"写证明 → 读报错 → 改"循环一轮 60 次工具调用，那就是一小时。

改用 `leanprover-community/repl` 常驻进程后：**首次 import 约 90s，之后每次检查 5–60ms**。
知识库里已证的声明通过 environment 链累积在活着的进程里，永远不需要重新 import：

```
base_env   = import Mathlib
kb_env     = base_env + 所有已证节点（按拓扑序 replay）
检查候选证明 → 在 kb_env 上跑，丢弃产生的新 env
证明通过   → commit，kb_env 前进
```

磁盘上 `lean/AFTD/Kb/*.lean` 每个节点一个模块，用于 `lake build` 的**独立离线复验**
（`python3 -m aftd verify`）——即不依赖 REPL 的可复现性保证。

REPL 应用的 Lean 选项与 `lean/lakefile.toml` 的 `[leanOptions]` 保持同步
（`Config.lean_options` 是单一来源）。否则 REPL 会比离线复验更宽松，出现
"REPL 通过、`lake build` 失败"的假阳性。

---

## 安装

```bash
# 1) Lean 4 + Mathlib + REPL（首次要下载 ~5GB 的 Mathlib olean 缓存，约 10–20 分钟）
bash scripts/setup_lean.sh

# 2) Python
pip install -r requirements.txt

# 3) 凭证（按 provider 二选一）
export ANTHROPIC_API_KEY=sk-ant-...        # provider = "anthropic"（默认）
#   或 `ant auth login`（SDK 会自动读取 ~/.config/anthropic 下的 profile）
export GEMINI_API_KEY=...                  # provider = "gemini"
#   或把 key 写进 api_keys/gemini_api.txt（路径由 gemini_key_file 指定）

# 4) 初始化数据库并热身 REPL
python3 -m aftd init --warm
```

## 运行

```bash
# 无限跑，Ctrl-C 优雅停止（状态在 SQLite 里，随时可续跑）
python3 -m aftd run

# 选 domain（默认只跑 tcs）
python3 -m aftd run --domain optimization
python3 -m aftd run --domain tcs,probability_statistics
python3 -m aftd run --domain all

# 带预算
python3 -m aftd run --hours 8 --cost 50
python3 -m aftd run -n 20 --topic automata

# 观察
python3 -m aftd domains -v                # 所有 domain / topic 与进度
python3 -m aftd status --domain all       # 各 topic 覆盖度 + token 用量
python3 -m aftd nodes --status stuck -v   # 卡住的节点
python3 -m aftd show halting_undecidable  # 单个节点（含证明）
python3 -m aftd events -n 60              # 最近的 agent 活动

# 导出
python3 -m aftd export --out export/kb.md
python3 -m aftd graph --out kb.dot && dot -Tsvg kb.dot -o kb.svg
python3 -m aftd verify                    # 用 lake build 完整离线复验（慢）
```

## 配置

复制 `aftd.config.example.json` 成 `aftd.config.json` 即可覆盖默认值。

`active_domains` 默认是 `["tcs"]`——一次跑摊到全部 44 个 topic 上会太散，
所以开别的 domain 是显式动作（改配置，或 `--domain`）。设成 `[]` 表示全开。

三个 agent 默认都用 `claude-opus-5`（prover 用 `effort: xhigh`，因为长链 agentic 推理
最吃 effort）。想省钱可以把 proposer 降到 `claude-sonnet-5`；**不建议降 prover**——
Lean 证明是这里最难的部分，弱模型会大量浪费 Lean 循环。

### 换 provider

`provider` 支持 `"anthropic"`（默认）和 `"gemini"`。agent 循环本身与 provider 无关，
只有 `llm.make_llm` 这一处分叉；`llm_gemini.py` 把 Google Generative Language REST API
包装成同一个 `Reply`，并且把 Gemini 的原始 part 原样存回历史——Gemini 3 的
`thoughtSignature` 必须逐字带回去，多轮工具调用才不会失忆。只用标准库 HTTP，
所以 `anthropic` 仍是唯一的第三方依赖。

```json
{
  "provider": "gemini",
  "gemini_key_file": "api_keys/gemini_api.txt",
  "manager":  {"model": "gemini-3.8-flash", "effort": "high",  "max_tokens": 32000},
  "proposer": {"model": "gemini-3.8-flash", "effort": "high",  "max_tokens": 32000},
  "prover":   {"model": "gemini-3.8-flash", "effort": "xhigh", "max_tokens": 48000}
}
```

`effort` 映射到 Gemini 的 `thinkingLevel`（只有 low/medium/high，`xhigh`/`max` 饱和到
high）；`gemini-2.x` 走 `thinkingBudget`。成本读数用的是公开列表价，preview 模型是估值。

`workers > 1` 会并行证多个互相独立的节点，每个 worker 占一个 REPL 进程
（每个约 4–6 GB 常驻内存，请按内存量设置）。

## 加一个新 domain

在 `aftd/curriculum.py` 里追加一个 `Domain`，然后把名字加进 `DOMAINS`：

```python
NEW = Domain(
    "differential_geometry", "Differential Geometry",
    "这个 domain 是什么，一段话。",
    "Mathlib 里已有的东西在哪：`Mathlib/Geometry/Manifold/` ...",   # 这条很关键
    (Topic("smooth_manifolds", "Smooth Manifolds", "覆盖范围...", 20),
     ...),
)
```

`mathlib_hint` 不是装饰——它决定了 agent 是站在 Mathlib 肩上，还是自己重造一套
劣质定义然后与整个 Mathlib 生态失联。topic 名字在所有 domain 间必须唯一
（启动时会断言）。改完直接 `python3 -m aftd init`：新 topic 会写入，
被改名/删掉且没有节点挂着的旧 topic 会自动清理。

---

## 目录

```
aftd/
  config.py        配置（含 active_domains、lean_options）
  store.py         SQLite：节点、边、domain/topic、事件、用量；拓扑序、环检测、就绪队列
  repl.py          常驻 Lean REPL 进程池 + environment 链
  lean.py          验证层：elaborate、公理检查、模块物化
  kb.py            唯一写入口，维护所有不变式
  retrieval.py     Mathlib / 知识库检索（纯 Python 正则，全库扫描 0.3s）
  curriculum.py    domain → topic 课程表与覆盖目标
  llm.py           Anthropic API 封装（streaming、adaptive thinking、prompt caching）+ provider 工厂
  llm_gemini.py    Gemini 后端（同一个 Reply 契约，保留 thoughtSignature 往返）
  prompts.py       三个 agent 的 system prompt
  agents/          base（工具循环）/ proposer / prover / manager
  orchestrator.py  确定性调度器
  cli.py           命令行
lean/              Lean 4 项目（Mathlib + 生成的 AFTD/Kb/*.lean）
tests/
  test_curriculum.py  domain 层（秒级，不需要 Lean / API key）
  test_pipeline.py    端到端连通性（脚本化 LLM + 真实 Lean，不需要 API key）
```

## 当前课程表

| domain | topics | target |
|---|---|---|
| `tcs` | 可计算性、自动机与形式语言、复杂度类、层次定理、NP 完全性、空间复杂度、电路下界、随机计算、交互式证明与 PCP、近似与不可近似、算法、数据结构、图论、组合、信息论与编码、密码学、学习理论、证明复杂度、分布式与并行、流式与亚线性、通信复杂度、在线算法、量子、代数与格复杂度 | 505 |
| `optimization` | 凸分析、LP 对偶、一阶方法收敛率、次模与组合优化、整数与多面体优化 | 115 |
| `probability_statistics` | 测度论概率、极限定理、集中不等式、估计理论、假设检验、minimax 下界 | 135 |
| `logic_foundations` | 集合论、模型论、证明论、不完备性与可定义性 | 75 |
| `game_theory_economics` | 均衡、社会选择、机制设计与拍卖、匹配市场、一般均衡与合作博弈 | 95 |

---

## 已知边界

* **Mathlib 各 domain 的地基厚度差别很大。** 概率统计和逻辑的基础很扎实（`Mathlib/Probability/`、
  `Mathlib/MeasureTheory/`、`Mathlib/ModelTheory/`、`Mathlib/SetTheory/`）；
  TCS 的可计算性部分不错但复杂度类几乎空白；博弈论的解概念基本没有。
  地基薄的地方系统会先自己造定义——所以 Manager 对**定义**的审查是全流程最要紧的一环。
* **形式化的忠实性无法机械保证。** Lean 能保证"这个证明证的是这个命题"，不能保证
  "这个命题就是你想说的那个定理"。系统用三重防线缓解：definition 的 sanity 引理、
  Manager triage、以及 informal 与 formal 必须并列存储便于人工抽查。这仍然需要人看。
* **成本是真实的。** 一次 prove 尝试最多 60 轮工具调用。先用 `--cost` / `-n` 小规模跑，
  用 `python3 -m aftd status` 看 token 消耗再放开。
* 首次 `import Mathlib` 每个 worker 90 秒；`workers` 调大时启动会相应变慢。
