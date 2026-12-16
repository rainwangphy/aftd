# AFTD — Auto-Formalizing Theoretical Domains

[English](README.md) | 中文

用 Lean 4 + Mathlib 自动形式化**理论学科**。三个 agent 围绕一张**定理依赖 DAG** 协作，
持续产出机器验证过的定理。

课程表分两层：**domain → topic**。TCS 是其中一个 domain（24 个 topic），
另外还有 optimization、probability & statistics、logic & foundations、
game theory & economics、physics。加一个新 domain 就是在 `aftd/kb/curriculum.py` 里追加一段数据。

* **Manager** 拥有这张 DAG：审查新命题、把卡住的难定理拆成引理阶梯、维护无环性、
  按覆盖度决定下一轮方向。
* **Proposer** 在指定 domain/topic 下工作：既**转录文献里的已知结果**，也**自己提出
  新命题**（推广、逆命题、跨 topic 的桥），必要时还可以提出**新概念**——但概念在命名前
  必须先搜过 Mathlib 和知识库，已有的就用人家的。每条都要通过 Lean 类型检查和**双向
  往返验证**。自己出题照 skill `.claude/skills/pose-research-questions` 走：从论文的
  开放问题和新结果出发，标明出题模式（pattern），**先算小情形再猜**——pitch 必须引用
  本次调用里跑过的 `compute`/`experiment`，或说明为什么没有小情形可算，Referee 看到的是代码和输出。
  `compute` 在 bubblewrap 沙箱里跑 Python（SymPy、SciPy、NetworkX、PySAT、Z3、OR-Tools CP-SAT、PARI、nauty `geng`；
  断网、看不到用户文件、限时限内存），环境由 `compute_python` 指定；配了 `compute_sage_python`
  时还可以用 SageMath（`engine: "sage"` / `aftd compute --sage`，单独的 conda 环境，适合精确谱与特征多项式、
  多项式环与 Gröbner 基、群（GAP）、组合设计）；算出来的只是证据，结论仍要过 Lean。
* **Prover** 一次只证**一个**节点；证不出来时以结构化的方式上报（`request_decomposition`），
  而不是硬扛或偷偷证一个更弱的东西。

调度器本身**不是 LLM**——做什么、什么时候放弃、什么时候拆分，全部由 DAG 上的确定性规则
决定。agent 只提供判断力（什么值得写、怎么证、怎么拆）。这个分工是长时间自动运行不跑偏的
关键。

**两层。** 上面三个 agent 用便宜的模型（Gemini Flash、DeepSeek Flash），在常驻的 daemon 里
全天证明。它们做不了的交上一个 inbox，由**前沿 agent** 处理：Claude Code 和 Codex，各自按
自己的额度和时段开 session。开放问题的主命题另有一条 Codex 专属的**深挖队列**，每次给几个
小时。见"每日循环"一节。

---

## 为什么定理很复杂时也不会乱

| 机制 | 作用 |
|---|---|
| **一个节点 = 一条 Lean 声明** | 没有会无限膨胀的大文件；每个工作单元大小可控。 |
| **Prover 的上下文有界** | Prover 只看到目标命题 + 直接依赖的**签名**（不含证明）+ 检索到的 Mathlib 引理。知识库从 10 条长到 1000 条，prompt 大小基本不变。 |
| **名字必须名副其实** | 研究者是按名字浏览知识库的，所以名字是一种关于内容的声明。`p_subset_np_inter_conp` 而绑定变量是 `(P NP : Language α → Prop)`——它其实对任意两个谓词成立，`NP` 被量化掉了，但在索引里读起来像一条关于 P 和 NP 的结果。这类**机械拒**（名字里的词是被量化掉的绑定变量），在任何模型调用之前。往返验证对此是盲的：Lean 与 informal 一致，不一致的是名字与两者。名字冒用**已命名定理**（`konig_...` 却不是 König）则交给 Manager triage 判。 |
| **不许重新发明概念** | Proposer 既转录文献里的已知结果，也提出自己的新命题和（少数时候）新概念。但新定义要么引用文献，要么**证明自己搜过**——`original` 的 `def` 必须在本次调用里真的跑过 `mathlib_find_decl`/`mathlib_grep` **且** `kb_search`，否则在任何模型调用之前被拒。私自重述一遍 `NP` 会把命题从库里关于真 `NP` 的所有引理上切断，而且下游一切静默继承。 |
| **双向往返验证** | 每条命题往两个方向各翻译一次，两边都得一致才收。**Lean → 自然语言**：一个看不到 informal 文本的模型只读 Lean（及展开后的定义），写出它到底在断言什么，再比对 Proposer 的声明。**自然语言 → Lean**：另一个看不到 Proposer 的 Lean 的模型，只按 informal 文本重写一份签名；先让 **Lean 自己**尝试互推（能推出来就是机器验证过的判定），推不动再交给模型比对两份签名。不一致就打回，Proposer 修改后重提，最多 `roundtrip_max_rounds` 轮。 |
| **`#print axioms` 是唯一裁判** | 只接受 `propext` / `Classical.choice` / `Quot.sound`。这一条同时封死了 `sorry`（`sorryAx`）、`native_decide`（`Lean.ofReduceBool`）和 agent 自己声明的 `axiom`。LLM 说"我证出来了"不算数。 |
| **结构化升级路径** | 卡住不是失败。Prover 调 `request_decomposition` 交出它需要的引理（且已类型检查过）+ 装配计划，Manager 审查后加进 DAG，父节点自动回到队列等子引理证完。 |
| **深度与拆分预算** | `max_depth`、`max_decompositions` 硬上限。拆到头还证不出来就退役该节点，而不是无限递归。 |
| **建边即查环** | `Store.add_edge` 拒绝任何会形成环的边，DAG 永远是 DAG。 |
| **两层覆盖度驱动选题** | 每个 topic 有 `target`；调度器在**激活的 domain 内**按 `deficit / (1 + open)` 选下一个 topic，并对最近用过的 topic 降权。"覆盖所有相关领域"是机械保证的，不是靠祈祷。 |
| **Manager triage** | 新命题定期复审：重复、平凡、真空（vacuous）、与数学不符的直接拒掉。**新定义**尤其重点审——一个错的 `NP` 定义会让下游全部"证明"变得毫无意义。 |
| **长期记忆，机械拦截** | 知识库（和网站）只留成功的结果；记忆是第一手记录，比它多：每一次尝试（成功或失败）的思路、卡住的那一步、排除的路线、最后一版候选证明和原始工具调用轨迹，每一次实验（`#eval`/`decide` 小情形）的代码和输出，以及每条被拒命题的结论。命题按**指纹**认（去掉名字、α-重命名绑定变量、去注释；能用 Lean 时再加 elaborate 后的类型），所以换名字、换变量名重提同一条命题，在唯一写入口 `add_declaration` 处、任何模型调用之前就被拒，并附上原因和"满足什么才能重试"。`disproved`/`vacuous`/`trivial`/`duplicate_of` 永不重试；`out_of_reach` 等在相关引理被证出、换更强的 prover（Claude Code）、或冷却期满且知识库增长后放行。`aftd memory search/show` 查询。 |
| **证伪由 Lean 判** | Prover 认为命题为假时，反命题由命题自己的签名机械构造（`¬ (∀ 绑定变量, 结论)`），证出来才记为 `disproved`；没证出来就把反命题排进队列。 |
| **平凡探针** | `original`/`literature` 定理入库前，固定的自动化组合和 `exact?` 在 heartbeat 限制内各试一次：`exact?` 直接找到现成引理的按重复拒；`original` 被自动化证掉的按平凡拒；平凡的 `literature` 转录直接以已证入库。 |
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

# 文献语料库
python3 -m aftd papers refs --topic np_completeness   # 这个 topic 该读什么
python3 -m aftd papers add 2301.04246 --subdir tcs    # 拉一篇 arXiv 进语料库
python3 -m aftd papers list

# 每日研究循环：读论文 → 提问题转 Lean → 证明 → 解释 → 更新网站（见"每日循环"一节）
python3 -m aftd daily
python3 -m aftd daily --no-publish           # 不提交、不更新网站
python3 -m aftd daily --phase read           # 分阶段：read / prove / publish / report
python3 -m aftd add spec.json --daily        # 外部写好的命题/证明，经 Lean 检查后入库
python3 -m aftd import spec.json --estimate  # 别人写的 Lean 证明：先估算（不跑 Lean）
python3 -m aftd import spec.json             # 再在本地编译，过了才入库（见"别人写的 Lean 证明"）
python3 -m aftd scout                        # 只读论文：最近几天的 arXiv + 会议论文
python3 -m aftd scout --arxiv 2610.01024     # 只读指定的论文
python3 -m aftd problems                     # open problem 清单
python3 -m aftd problems show OP-4

# 长期记忆：试过的、失败的、算过的（比知识库多）
python3 -m aftd memory search "pumping"       # 结论 + 尝试 + 实验
python3 -m aftd memory show some_node --trail # 一条命题的全部记录，含候选证明和工具调用
python3 -m aftd memory unblock some_node --reason "..."
python3 -m aftd memory backfill               # 把已有数据库的历史补进记忆（可重复）
python3 -m aftd add spec.json --override-memory "为什么这次不一样"

# 忠实性抽查：Lean 读回自然语言，英文再形式化回 Lean，两边比对
python3 -m aftd audit --domain tcs --write
python3 -m aftd audit --name halting_undecidable -v --lean

# 把证明讲成人话（见"解释器"一节）
python3 -m aftd interpret --name self_halting_problem_undecidable
python3 -m aftd interpret --domain tcs --write --lang 简体中文
# 只跑 Lean、不调模型：补齐每条定理每个 tactic 前后的目标（网站的证明步进器用）
python3 -m aftd trace --dry-run             # 看要补哪些
python3 -m aftd trace --workers 3           # 可中断、可续跑；--retry-failed 重试失败的

# 导出
python3 -m aftd export --out export/kb.md
python3 scripts/board.py --out board.html # 成果展示板（含致谢），见下一节
python3 scripts/publish.py                # 发布到公开仓库 aftd-platform，见"公开站点与社区问题"
python3 scripts/dag_page.py --out dag.html
python3 -m aftd graph --out kb.dot && dot -Tsvg kb.dot -o kb.svg
python3 -m aftd verify                    # 用 lake build 完整离线复验（慢）
```

## 别人写的 Lean 证明

`aftd import` 把别人仓库里的 Lean 证明搬进知识库：**来源钉死在一个 commit 上，
在本地重新编译，过了才算**（`aftd/kb/lean_import.py`）。spec 和 `aftd add` 一样是 JSON
列表，每条多几个字段，说这段 Lean 从哪来：

```json
[{"name": "imo1964_p1b", "kind": "theorem", "topic": "elementary_number_theory",
  "statement": "theorem imo1964_p1b (n : ℕ) : ¬ 7 ∣ (2^n + 1)",
  "proof": ":= by ...",
  "informal": "...", "provenance": "literature", "source": "IMO 1964, Problem 1(b)",
  "repo": "https://github.com/dwrensha/compfiles",
  "commit": "47b19bbfe5f38dc49379a6b53008d2909c4d71c5",
  "path": "Compfiles/Imo1964P1.lean",
  "from": "Imo1964P1.imo1964_p1b"}]
```

* **来源由代码核对，不靠声明。** commit 必须是完整的 40 位哈希（分支和 tag 会动）。
  代码按名字（`from` 给出原名，可以是 `{我们的名字: 原名}` 覆盖 helpers）在被引文件里
  找到每一条要编译的声明，去掉注释和排版后逐条比对：**verbatim**（原样）、
  **adapted**（为了在这里编译改过，diff 保存下来，网站上可展开看）、**added**（这里
  写的，原文件里没有）。主声明必须在原文件里找得到，否则就不是导入。
* **作者和许可证。** 作者取自文件头的 `Authors:`，许可证取自该 commit 的 `LICENSE`
  （spec 里写了就必须和 `LICENSE` 一致）。模块会发布到公开仓库，所以只收宽松许可证
  （Apache-2.0、MIT、BSD、ISC、CC0、Unlicense、CC-BY-4.0）；其他的要
  `--license-note "为什么可以用"`，理由记在记录里。版权行原样写进模块头。
* **出处标签不变，另加一层"谁写的 Lean"。** `provenance` 仍然说结果是谁的（默认
  `literature`，`source` 默认是那个仓库）；导入的东西不能标 `original`。
  `meta["lean_from"]` 记仓库、commit、文件、作者、版权、许可证、对方的 toolchain、
  我们编译时用的 Lean/Mathlib，以及每条声明的比对结果。模块头的 Provenance 行和网站
  （"imported Lean" 徽章、结果页的 "Lean proof" 一行，每条声明链到原文件的那一行）
  都写明这些。
* **只读，不执行。** 被引的文件是数据：elaborate Lean 时能跑代码，所以含 `#eval`、
  `run_cmd`、`initialize`、`elab`/`macro`/`syntax`、`@[extern]`、`IO`、`unsafe` 的
  导入在 Lean 看到之前就被拒。对方的项目从不构建，只编译我们搬过来的那几条声明。
* **算力预算。** 超预算的在跑 Lean 之前就拒：非空行超过 `import_max_lines`（2000），
  或者 `set_option maxHeartbeats` 超过 `import_max_heartbeats`（4000000；0 = 不限，
  一律拒）。elaborate 限时 `import_check_timeout`（600s），离线 `lake build` 限时
  `offline_gate_timeout`。`--estimate` 只做取文件、比对、许可证、预算，不碰 Lean，
  先用它看一遍要编译什么。
* **编译还是同一道门。** 先在 REPL 里整段编译（含 `#print axioms`），通过了才入库，
  不通过不留任何痕迹；然后照常离线 `lake build` 该模块，通过才记为 proved。**只有我们
  自己的 `lake build` 通过的才入库**：REPL 里加载着整个知识库，单独构建模块时只有它的
  依赖，所以 REPL 过了、`lake build` 没过的也有（比如 `open` 了一个依赖里没有的命名空间）。
  这样的导入条目——定理和定义一样——什么都不留，名字也不退役，改好 spec 重跑即可。
  （导入之前就已在库里的命题例外：它留下，`lean_from` 删掉、指派给 claude，不会以别人
  的名义挂一个没编译过的证明。）别人的证明常常是为另一个 Mathlib 写的，要改了才能编译：
  在 spec 里改，diff 自动记下并公开。

* **文件上下文写出来，不算改动。** 一条声明在原文件里依赖它所在位置生效的
  `open`、`variable`、`include`、`set_option`、局部记号等。导入时把这些命令作为
  `cmd in` 前缀原样写在声明前面（spec 的 `context` 字段列出它们），Lean 按同样的
  规则处理，比对时只剥掉这些前缀，且每一条都必须真的出现在原文件里；命名空间写进
  名字、去掉 `private`（每个节点是单独的模块）、给匿名 instance 写上 Lean 给它起的
  名字（`from` 用 `"@path:line"` 指向原处），也都不算改动。除此之外的任何差别都记为
  adapted。文件级的 `set_option maxHeartbeats 0`（不限）不照搬。另外三种也不算改动：
  原文件在 `namespace A` 里写的相对 `open X`，写成它实际打开的 `open A.X`；对方项目
  自己的 `autoImplicit` / `relaxedAutoImplicit`（Lean 默认开，我们的 lakefile 关），
  核对过对方 lakefile 之后作为 `set_option … in` 写出来；全局的 `attribute [instance] …`
  不是后面声明的上下文，而是跟着它修饰的那条声明进同一个模块（名字写全），import
  这个模块的都拿得到，和原项目里 import 那个文件一样，这一行也单独记录、链到原文件。

单元测试 `tests/test_lean_import.py`（秒级，不需要 Lean、不联网）。

### 从 TCSlib 导入

[TCSlib](https://github.com/Shilun-Allan-Li/tcslib)（Apache-2.0）自带 Lean 算出的逐条声明
依赖图 `dep_graph.json`。`scripts/tcslib_spec.py` 用它为指定的结果取出整条依赖闭包，
按依赖顺序每条声明生成一个 `aftd import` 条目（上下文前缀、`depends_on`、topic、
出处；要的结果和所有定义标 `literature`，其余标 `lemma`；非正式陈述取自 TCSlib 自己的
数据集）。文件没有 `Authors:` 行时，作者取该文件到这个 commit 为止的 git 提交者（只取
名字，注明出自 git 历史）。依赖图来自 `.ilean`，偶尔把引用记到错误的声明上，脚本只保留
Lean 可能允许的依赖（同文件里更早的，或被导入模块里的）。

```bash
git clone https://github.com/Shilun-Allan-Li/tcslib ~/src/tcslib     # 只当数据读
python3 scripts/tcslib_spec.py ~/src/tcslib names.txt -o tcslib.json  # names.txt：每行一个 Lean 名字
python3 -m aftd import tcslib.json --estimate                        # 不跑 Lean
python3 -m aftd import tcslib.json                                   # 编译、入库
```

spec 里可以给每条加 `"clone": "~/src/tcslib"`，从本地 clone 读文件而不访问 GitHub。
已经入库的条目重跑时跳过，所以失败后改好 spec 重跑即可。

## 展示板与致谢

`scripts/board.py` 把所有**已机器验证**的声明渲染成一张自包含的 HTML 页面：按
domain → topic 分组，可搜索、可按 theorem/definition/资助人筛选，每条都能展开看
Lean 源码和 `#print axioms` 的结果。这是给"不会逐行读 Lean 的人"看的那一版
（`aftd export` 是同样内容的 Markdown，`scripts/dag_page.py` 是依赖图）。

```bash
python3 scripts/board.py --out board.html
```

谁出的钱写在 `funding.json` 里（照着 `funding.example.json` 抄，`at` 是到账日期）：

```json
{"currency": "USD",
 "grants": [{"funder": "Ada Lovelace", "amount_usd": 120,
             "at": "2026-09-05", "url": "", "note": "seed grant"}]}
```

归属不是拍脑袋，是**按时间顺序的提取（drawdown）**：每一次 API 调用都记在"当时
已经到账、且还有余额的最早那笔 grant"上；发生在第一笔 grant 之前、或所有 grant
都花光之后的调用算作无人资助。一条声明归给**为它那一段窗口买单的人**——窗口在
Lean 接受它的那一刻结束，所以提案、失败的尝试、往返验证的开销都算在里面，而不
只是最后那次成功的证明。页面上每条结果因此会带上资助人的名字，底部的**致谢**
列出每位资助人、金额、他们的钱实际付掉了多少、以及有多少条结果署了他们的名字。
`funding.json` 为空时整个致谢区块不出现，页面照常可用。

核对这套账的单元测试在 `tests/test_board.py`（秒级，不需要 Lean / API key）。

## 公开站点与社区问题

对外的一切放在单独的公开仓库 **[rainwangphy/aftd-platform](https://github.com/rainwangphy/aftd-platform)**，
网站在 <https://rainwangphy.github.io/aftd-platform/>（GitHub Pages，英文）：首页、全部
结果、**每条声明一个永久页面**（陈述、证明、依赖/被依赖、`#print axioms`、它回答的社区
问题、针对它的质疑）、社区问题页、提交指南。别人通过 **GitHub Issue 表单**提交问题
（`problem`）或质疑某条结果（`verdict`），讨论在 Issue / Discussions 里公开进行。
agent 的实现只在本仓库，不公开。

**公开仓库是本仓库的产物，从不手改。** 它的内容全部来自这里：

| 本仓库 | 公开仓库 |
|---|---|
| `platform/**`（网站、表单、workflow、README、programme） | 仓库根目录 |
| `lean/` 的 lakefile、toolchain、manifest、`AFTD.lean`、`Prelude.lean`、`AFTD/Kb/**` | `lean/` |
| 数据库 → `scripts/snapshot.py` | `web/data/kb.json.gz` |

发布只有一条命令：

```bash
python3 scripts/publish.py            # 同步 + 检查 + 在 ../aftd-platform 里 commit
git -C ../aftd-platform push          # 发布：push 之后 CI 构建并部署网站
python3 scripts/publish.py --push     # 两步合一
python3 scripts/publish.py --no-commit  # 只同步和检查，留给你看 diff
```

它在 commit 之前先跑一遍公开仓库自己的 CI 会跑的东西，过不了就不提交：每条声明都有
Lean 模块、每个模块都被 `AFTD.lean` import（没被 import 的模块 `lake build` 根本不查）、
每个 import 都存在、`tests/test_web.py` 和站点构建都通过。本地已删除/改名的模块在公开
仓库里也删掉；公开仓库里手工加的其他文件（LICENSE、CNAME）不动。commit 信息由新旧
快照的差异生成（新增了哪些声明、按 domain 分组），所以公开仓库的历史就是每次运行新增
了什么的记录。公开仓库有未提交的改动时会拒绝发布（`--force` 覆盖）。

改网站就改 `platform/`，然后 publish。本地预览：

```bash
python3 scripts/snapshot.py                        # -> platform/web/data/kb.json（不入库）
python3 platform/web/build.py --out _site && python3 -m http.server 8765 --directory _site
```

**News。** 首页的 News 版块（`#news`，不单独占导航栏；最新 4 条展开，更早的折叠在
"Earlier news" 里）由 `platform/web/news.json` 手写生成，用来公布上线的新功能（`"kind": "launch"`）和新证明的
命题（`"kind": "proof"`）。加一条就是在 `entries` 里加一个对象，然后照常 publish：

```json
{"date": "2026-10-02", "kind": "proof", "title": "Catch-Up on {1, …, 11} is a draw",
 "body": "第一段。\n\n第二段，`反引号` 排成代码。",
 "declarations": ["catch_up_value_icc_eleven"],
 "links": [{"label": "Open the Knowledgebase", "href": "knowledgebase/"}]}
```

`proof` 条目必须列出它公布的声明，而且每一条都得是快照里 Lean 验证过的定理（公理干净），
否则构建直接失败、publish 不提交——没过 Lean 的东西不能在 News 里叫 proved。`links` 可选，
不带协议的 `href` 相对站点根目录。同一天的条目按文件里的顺序排。

**审核靠标签。** 新提交只有 `problem` 标签，网站上**只计数、不展示内容**（每次尝试都
花 token，也不替没审过的文本背书）。维护者打上 `accepted` 后，它出现在 Problems 页；
`declined` / `duplicate`，或以 "not planned" 关闭，归入 Declined。之后的状态由知识库
决定：节点的 `meta["problem"]` 等于 issue 号，即算作回答它的声明——全部 proved 为
**Proved**，有 stuck 为 **Needs help**，否则为 **In progress**。目前关联要手工写：

```bash
sqlite3 state/kb.sqlite3 "UPDATE nodes SET meta=json_set(meta,'$.problem',12) WHERE name='foo'"
```

**安全。** Issue 里的一切都不可信：`build.py` 全部转义；workflow 从不把 issue 内容拼进
`run:`；提交者给的 Lean 只作参考文本展示，**绝不直接 elaborate**（Lean 在 elaborate
时能执行代码：`#eval`、`run_cmd`、`initialize`）。

**公开仓库的一次性设置**：设为 Public；Settings → Pages → Source 选 **GitHub Actions**；
建标签 `problem`、`verdict`、`accepted`、`declined`；打开 Discussions。

`platform/web/` 只用标准库，公开仓库的 CI 不装 aftd。测试：`platform/tests/test_web.py`
（表单与解析器一致、状态判定、转义、未审核内容不外泄；公开 CI 每次部署前都跑）和
`tests/test_publish.py`（同步、删除旧模块、拒绝发布的各种情况、commit 信息）。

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

```bash
python3 -m aftd blog list                # 待审的草稿
python3 -m aftd blog show SLUG           # 一篇，Markdown，附要编辑的文件
python3 -m aftd blog approve SLUG        # 再检查一遍，放到网站目录
python3 -m aftd blog drop SLUG --why "…"
python3 -m aftd blog draft --days 7      # 手动起草（平时由 explain 步骤做）
```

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
- **Codex**（`codex exec`，模型 `codex_model`、强度 `codex_effort`）有自己的额度，按 `codex_hours`
  （默认全天）做。它跑在 Codex 的 workspace-write 沙箱里（打开网络，Lean 的 IR 目录可写），
  越出沙箱的操作交给 Codex 的自动审核（`--approve-for-me`）；`.codex/rules/frontier.rules`
  禁掉 force push、改历史、`rm -r`、`kill`、`sudo` 和发布步骤。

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
python3 -m aftd problems export            # -> export/open-problems.md（每次 scout 后自动重写）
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
4. **导出** `export/open-problems.md`。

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

## 配置

复制 `aftd.config.example.json` 成 `aftd.config.json` 即可覆盖默认值。

`active_domains` 默认是 `["tcs"]`——一次跑摊到全部 49 个 topic 上会太散，
所以开别的 domain 是显式动作（改配置，或 `--domain`）。设成 `[]` 表示全开。

三个 agent 默认都用 `claude-opus-5`（prover 用 `effort: xhigh`，因为长链 agentic 推理
最吃 effort）。想省钱可以把 proposer 降到 `claude-sonnet-5`；**不建议降 prover**——
Lean 证明是这里最难的部分，弱模型会大量浪费 Lean 循环。

### 换 provider

`provider` 支持 `"anthropic"`（默认）和 `"gemini"`。agent 循环本身与 provider 无关，
只有 `llm.make_llm` 这一处分叉；`llm/gemini.py` 把 Google Generative Language REST API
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

在 `aftd/kb/curriculum.py` 里追加一个 `Domain`，然后把名字加进 `DOMAINS`：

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

## 忠实性：从文献到 Lean，再双向读回来

Lean 只能保证"这个证明证的是这个签名"。它对"这个签名是不是你想说的那个定理"
一无所知。量词顺序反了、蕴含方向反了、假设写进了结论、定义碰巧等价于 `True`
——这些全都能完美通过类型检查，然后产出一个**机器验证过的错误定理**。那比没有
证明更糟，因为它看起来像进展。

所以命题进入知识库要过两道与 Lean 无关的关。

### 一、Proposer 转录已知结果，也提出新结果

Proposer 不只是誊抄教材。它有三种 provenance，每条提交都要声明是哪一种：

| provenance | 是什么 | `source` 填什么 |
|---|---|---|
| `literature` | 文献里写着的定理或**定义**，忠实转录 | 具体出处：`Sipser, Thm 1.70`、`Cook 1971`、语料库路径 |
| `lemma` | 通往某个已知结果的中间引理，文献里没有单独命名 | 它服务的那个目标 |
| `original` | **它自己提出的**：一条没人写下来过的命题（推广、逆命题、值得命名的特例、跨 topic 的桥），或者少数情况下一个没人研究过的**概念** | 锚定概念的出处；必须填 `rationale`；如果是新概念还必须填 `prior_art` |

prompt 里明确要求一个 batch 要**有意识地混合**这三种：全是转录就永远追不上教材，
全是自创就会飘离这个学科。`original` 是知识库超出"教材形式化"的地方。

#### 不许重新发明概念，但允许提出新概念

这条规则不是"禁止新概念"——领域就是靠给没人命名过的东西命名长出来的，一个只能
转录定义的系统永远追不上它在转录的那本教材。规则更窄，而且是关于**命名之前先去看**：

* **人类研究者已经研究过这个概念** → 用他们的：他们的名字、他们的表述，并引用。
  私自重述一遍 `NP`、`Language.IsRegular`、某个 Mathlib structure，不是一个中性
  选择——它把你的命题从库里关于真正那个概念的**所有引理**上切断了，读者也没法把
  你的定理接到他已知的任何东西上。这是能进知识库的最有害的东西，因为建在它上面的
  一切都会静默地继承这个问题。
* **没人研究过** → 那就提你自己的。标 `provenance: "original"`，并在 `prior_art`
  里写清你搜了什么、搜到的为什么不合用。这是正当贡献。

新定义（`def`/`abbrev`/`structure`/`class`/`inductive`/`instance`）因此站在两种
理由之一上，系统**机械检查你声称的是哪一种**：

| provenance | 接受条件 |
|---|---|
| `literature` | 必须有真实 `source` 引用。复杂度类 Mathlib 没有、确实要在这里建，但 `NP` 出自 Arora & Barak、`TimeBounded` 出自 Sipser。 |
| `original` | 必须**在本次调用里真的搜过**：`mathlib_find_decl` 或 `mathlib_grep`，**并且** `kb_search`。没搜过直接拒——两种情况的区别只能靠去看才能确立。再加 `prior_art` 记录搜到了什么。 |

拒绝发生在**任何模型调用之前**，不花钱。

系统能检查的只是"这个问题被问过了"。**概念到底是不是真的新，是 Manager 在 triage
时的判断**——它会自己重搜一遍，重复了就拒掉并指出重复的是哪个已有概念，真的没有
就收下，并检查有没有配 sanity 引理。

新**命题**没有这个要求：推广、逆命题、跨 topic 的桥，随便提，该提。只有概念需要先搜。

#### 文献从哪来

`aftd/kb/curriculum.py` 里每个 topic 都带一份 canonical references——这个领域的研究者
真正在读的教材和论文：

```bash
python3 -m aftd papers refs --topic np_completeness
#   Cook 1971, The complexity of theorem-proving procedures
#   Levin 1973, Universal sequential search problems
#   Karp 1972, Reducibility among combinatorial problems
#   Garey & Johnson, Computers and Intractability
#   Arora & Barak, ch. 2
```

这份清单会进 Proposer 的 prompt，同时它有一个本地语料库（`papers/`）可以真正
去读：`paper_index` 看有什么、`paper_search` 正则搜概念、`paper_read` 读上下文、
`paper_fetch` 现拉 arXiv 论文。把语料库填起来：

```bash
python3 -m aftd papers add 2301.04246 --subdir tcs --topics interactive
python3 -m aftd papers add-file ~/refs/sipser-ch4.pdf --subdir tcs \
        --topics computability --title "Sipser, ch. 4"      # .pdf 需要 pdftotext
python3 -m aftd papers list
```

语料库空着也能跑（退化成只用 prompt 里的 reference 清单），但弱很多。
细节见 [papers/README.md](papers/README.md)。

Manager triage 时按 provenance 分别审：`literature` 对着 source 查，
`lemma` 查它是不是真的通向它声称的目标，`original` 没有 source 可查，
就按 `rationale` 判——该收的要收，但用了没人认得的概念的一律拒。

### 二、双向往返验证：Lean 一致 **且** 自然语言一致

只做一个方向是不够的。回译（Lean → 英文）能抓住"Lean 说的不是 caption 说的"，
但抓不住一个写得足够含糊、以至于跟任何回译都对得上的 caption。所以还要反过来
做一次：**只看英文、看不到 Proposer 的 Lean**，独立重写一份签名；一份含糊的英文
会产生一份不同的形式化，这就是它暴露的时候。两个方向都过才算过。

每条候选命题在写进 DAG **之前**：

```
Proposer 交出 (informal 英文, Lean 签名)
   │
   ├─ 【Lean → 英文】盲回译：只看到 Lean + 它用到的知识库定义的**定义体**，
   │   看不到 informal 文本，写出这段 Lean 到底在断言什么
   │        ↓
   │   比对：量词顺序 / 蕴含方向 / 哪些是假设 / 论域 / 界的强度 / 是否 vacuous
   │        → faithful | imprecise | mismatch (+ vacuous)
   │
   └─ 【英文 → Lean】盲形式化：只看到 informal 文本 + 可用的定义（看不到原 Lean），
       独立写一份签名，并列出"英文没定死、我只能自己选"的每一处
            ↓
       ① Lean 自己先试：把一边当假设（`:= sorry`），用 tactic 去推另一边
            ↓
       ② tactic 推不动，才交给模型比对两份签名
            → equivalent | weaker | stronger | different (+ english_ambiguous)
```

**overall verdict**：两个方向都得通过。英文方向 `mismatch` 或 `vacuous` → 打回；
Lean 方向 `weaker` / `stronger` / `different` → 打回。`unknown`（Lean 判不了、
或者盲形式化那一步出错）**不算失败**——没有证据不是反面证据。

**盲**是整个设计的关键。同时看到两份文本的模型会把一边合理化成与另一边一致；
只看到一边的模型必须读它实际写了什么。回译时会把知识库里自己的定义**连定义体
一起展开**（递归两层）——不然 `IsRegular L` 只是一个名字，而一个碰巧等于 `True`
的 `IsRegular` 正是这道关要抓的东西。

#### Lean 的互推探针：能机器判定的就不问模型

`roundtrip_lean_probe` 让 Lean 先自己判两份签名是不是同一个命题。分两层，
因为它们需要的谨慎程度不同：

| 层 | 用的 tactic | 为什么可信 |
|---|---|---|
| **defeq** | `exact h` / `intros; exact h` / `apply h` | `exact` 只在目标与假设 defeq 时成功，**不可能绕过假设**。所以这一层不需要对照组。它抓的正是最常见的情况：同一个命题的两种写法。 |
| **搜索** | `solve_by_elim` / `tauto` / `simp_all` / `aesop` | 这些**能自己把目标证掉**，那样的"推导"什么都没证明。所以每次都配一个**去掉假设的对照组**，对照组也过就作废。 |

第二层的对照组不是理论洁癖：`∃ m : ℕ, n ≤ m` 和 `∃ m : ℕ, n < m` 是两个不同的
命题，但 `aesop` 两个都能直接证掉——没有对照组，探针会把它们判成 equivalent。
（这个假阳性在实现过程中真的出现过。）

实测：

| 两份签名 | 探针结论 |
|---|---|
| `(n : Nat) : n + 0 = n` vs `(m : Nat) : m + 0 = m` | `equivalent`（机器验证） |
| `(n : Nat) : n + 0 = n` vs `: ∀ n : Nat, n + 0 = n` | `equivalent`（机器验证） |
| `L.length = L.reverse.length` vs `List.length L = List.length (List.reverse L)` | `equivalent`（机器验证） |
| `∃ m, n ≤ m` vs `∃ m, n < m` | `unknown` → 交给模型（判为 `weaker`） |
| `∀ w, ∃ p, ...` vs `∃ p, ∀ w, ...` | `unknown` → 交给模型 |

判成 `equivalent` 时**直接短路**，不调用比对模型——机器验证过的等价没什么可议论的，
也省一次调用。深命题上探针基本永远是 `unknown`，这是预期内的：它命中时是判定，
不命中时闭嘴。

#### 处置

| verdict | 处置 |
|---|---|
| 两个方向都过 | 插入 |
| 英文 `imprecise` | 插入，但存的 informal 换成**验证过的**那段读回文本（原始声明留在 `meta.proposer_informal`） |
| 英文 `mismatch` / `vacuous` | 打回，附上盲读文本 |
| Lean `weaker`/`stronger`/`different` | 打回，附上那份独立写出来的签名，以及"你的英文没定死哪些地方" |
| `error` / `unknown` | 插入但标记，交给 Manager triage——一次网络故障不该丢掉一条命题 |

"来回几轮"由 Proposer 自己的工具循环完成：被打回就是一次被拒的提交，Proposer
拿着两份报告修改后重提，同一条声明最多 `roundtrip_max_rounds`（默认 3）轮，
超了就丢弃。往往该改的是**英文**——一个能被两种方式形式化的 caption，对着哪一种
都验不了。Manager triage 时也能看到每个节点两个方向的 verdict、盲读文本和盲形式化。

回过头审已经在库里的节点：

```bash
python3 -m aftd audit --name REComplete -v      # 单个节点
python3 -m aftd audit --domain tcs --write      # 一批，并把 verdict 写回 meta
python3 -m aftd audit --all --lean              # 连已通过的也重跑，并启用 Lean 探针
```

`--lean` 会热身一个 REPL（约 90s）以启用互推探针；不加就只用模型比对两份签名，
弱一些但秒开。

配置项：

```json
{
  "verifier": {"model": "claude-opus-5", "effort": "high", "max_tokens": 8000},
  "roundtrip": true,
  "roundtrip_forward": true,
  "roundtrip_lean_probe": true,
  "roundtrip_probe_timeout": 30,
  "roundtrip_max_rounds": 3,
  "papers_fetch": true
}
```

`verifier` 是回译、盲形式化和两次比对用的模型（每条命题每轮最多四次短的结构化
调用——Lean 探针判定为 equivalent 时是三次；可以比 proposer/prover 便宜，但
**不要比它们读得差**：它是错误形式化和"机器验证过的错误定理"之间唯一的一道关）。

* `roundtrip: false` — 整道关关掉，回到只靠 Lean elaborate。
* `roundtrip_forward: false` — 只做 Lean → 英文，省两次调用；代价是含糊的 caption
  抓不住了。
* `roundtrip_lean_probe: false` — 不让 Lean 试互推，两份签名只由模型比对
  （少几次 Lean elaborate，但丢掉了唯一机器验证的那部分）。
* `roundtrip_probe_timeout` — 每次探针 elaborate 的秒数上限（默认 30）。一次 check
  最多跑六次，而 `aesop` 不设限会把证明用的 180s 花光；需要想那么久的探针，本来
  也不是它该给的那种"便宜的机器判定"。


---

## 目录

```
aftd/
  cli.py           命令行
  config.py        配置（含 active_domains、lean_options）
  orchestrator.py  确定性调度器
  kb/              知识库
    store.py           SQLite：节点、边、domain/topic、事件、用量；拓扑序、环检测、就绪队列
    knowledge_base.py  唯一写入口，维护所有不变式
    curriculum.py      domain → topic 课程表、覆盖目标与 canonical references
    open_problems.py   open problem 清单与 scout 读过的论文；状态由链接节点推出
  agents/          LLM 驱动的部分
    base.py            工具循环
    tools.py           多个 agent 共用的工具
    proposer.py / prover.py / manager.py
    interpreter.py     把证明讲成人话
    weekly.py          解释器的周报：一周里 Lean 接受了什么
    scout.py           每日读论文：抓取 → 筛选 → 精读 → open problem 清单
  daily.py         每日循环：读 → 形式化 → 审查 → 证明 → 解释 → 新闻、提交、发布
    roundtrip.py       双向往返验证：Lean ⇄ 自然语言（各自盲），加 Lean 互推探针
    prompts.py         各 agent 的 system prompt
  search/          agent 读的东西
    retrieval.py       Mathlib / 知识库检索（纯 Python 正则，全库扫描 0.3s）
    literature.py      论文语料库：索引 / 正则搜索 / 阅读 + arXiv 抓取（HTML，无则 PDF）
    feeds.py           每日新论文：arXiv 分类 + 会议（comment 字段）、开放问题段落抽取
  lean/            与 Lean 打交道
    source.py          Lean 源码的纯文本处理：声明名、模块路径、禁用构造
    repl.py            常驻 Lean REPL 进程池 + environment 链
    env.py             验证层：elaborate、公理检查、模块物化
  llm/             模型客户端（__init__ 里是 provider 工厂）
    base.py            Reply 契约
    claude.py          Anthropic：streaming、adaptive thinking、prompt caching
    gemini.py          保留 thoughtSignature 往返
    deepseek.py
    rest.py            两个标准库 HTTP 后端共用的部分
lean/              Lean 4 项目（Mathlib + 生成的 AFTD/Kb/*.lean）
platform/          公开仓库 aftd-platform 的内容：web/（站点生成器）、.github/（表单、workflow）、README、programme
scripts/           board.py（展示板）、dag_page.py（依赖图）、snapshot.py（站点快照）、publish.py（发布到公开仓库）
tests/
  test_curriculum.py  domain 层（秒级，不需要 Lean / API key）
  test_pipeline.py    端到端连通性（脚本化 LLM + 真实 Lean，不需要 API key）
  test_roundtrip.py   往返验证关卡与论文语料库（秒级，不需要 Lean / API key）
  test_board.py       展示板的资助归属账（秒级，不需要 Lean / API key）
  test_interpreter.py 解释器的接地检查、反馈回合与失效判定（秒级，不需要 Lean / API key）
  test_weekly.py      周报：材料收集、机械检查、来源标签、复核、打回重写、发布与每日循环里的触发（秒级）
  test_publish.py     发布到公开仓库：同步、删除旧模块、拒绝发布的情况、commit 信息（秒级）
  test_deepseek_messages.py  DeepSeek 适配器按序应答每个工具调用（秒级，不需要网络）
  test_lean_options.py       REPL 与 `lake build` 用同一套 Lean 选项
  test_offline_gate.py       REPL 通过但 `lake build` 失败的不算 proved
  test_open_problem.py       开放问题挂起而非拒绝，并退出证明队列
  test_scout.py              每日读论文：抓取解析、引文核对、清单状态、与 Proposer 的链接
  test_daily.py              每日循环：选题、证明顺序与预算、新闻条目、提交锁、Manager 拒收规则
  test_replay_order.py       REPL 重放日志只在尾部增长
  test_used_nodes.py         依赖边从证明文本读出（含点号名）
  每个测试都是独立脚本：`python3 tests/test_xxx.py`
papers/            论文语料库（内容不入 git，见 papers/README.md）
```

## 当前课程表

| domain | topics | target |
|---|---|---|
| `tcs` | 可计算性、自动机与形式语言、复杂度类、层次定理、NP 完全性、空间复杂度、电路下界、随机计算、交互式证明与 PCP、近似与不可近似、算法、数据结构、图论、组合、信息论与编码、密码学、学习理论、证明复杂度、分布式与并行、流式与亚线性、通信复杂度、在线算法、量子、代数与格复杂度 | 505 |
| `optimization` | 凸分析、LP 对偶、一阶方法收敛率、次模与组合优化、整数与多面体优化 | 115 |
| `probability_statistics` | 测度论概率、极限定理、集中不等式、估计理论、假设检验、minimax 下界 | 135 |
| `logic_foundations` | 集合论、模型论、证明论、不完备性与可定义性 | 75 |
| `game_theory_economics` | 均衡、社会选择、机制设计与拍卖、公平分配（含开放目标：Garg–Sharma 未决的蕴含关系）、匹配市场（含开放目标：Shield-Core 上界）、一般均衡与合作博弈（含开放目标：Fried 的 swing rigidity 猜想）、组合博弈 | 175 |
| `physics` | 拉格朗日与哈密顿力学、量子力学、统计力学与热力学、狭义相对论与闵氏几何、经典场论与电磁学 | 110 |
| `number_theory` | 初等数论（含两个开放目标：crystal 分解唯一、弱连续序列的 1 在两端） | 30 |

---

## 已知边界

* **Mathlib 各 domain 的地基厚度差别很大。** 概率统计和逻辑的基础很扎实（`Mathlib/Probability/`、
  `Mathlib/MeasureTheory/`、`Mathlib/ModelTheory/`、`Mathlib/SetTheory/`）；
  TCS 的可计算性部分不错但复杂度类几乎空白；博弈论的解概念基本没有；
  物理有分析地基（内积空间、谱定理、ODE、测度论、遍历论）但没有物理本身——
  拉格朗日/哈密顿力学、闵氏时空、Maxwell 方程、系综全都要自己建。
  地基薄的地方系统会先自己造定义——所以 Manager 对**定义**的审查是全流程最要紧的一环。
* **形式化的忠实性仍然不是定理。** Lean 能保证"这个证明证的是这个签名"，不能保证
  "这个签名就是你想说的那个定理"。系统用五重防线缓解：文献锚定与 `source` 引用、
  往返验证（盲回译 + 语义比对）、definition 的 sanity 引理、Manager triage、
  以及 informal 与 formal 并列存储便于人工抽查。双向往返抓得住量词、方向、假设、
  论域、界的强度、vacuity，以及"caption 含糊到能被两种方式形式化"——最后这一条
  正是反方向（英文 → Lean）存在的理由，单向回译对它是盲的。剩下的洞：Lean 互推
  探针只在浅命题上命中，深命题上两个方向都退化成**模型在判断**，所以定期
  `python3 -m aftd audit` 加人工抽查仍然是必要的。
* **成本是真实的。** 一次 prove 尝试最多 60 轮工具调用。先用 `--cost` / `-n` 小规模跑，
  用 `python3 -m aftd status` 看 token 消耗再放开。
* 首次 `import Mathlib` 每个 worker 90 秒；`workers` 调大时启动会相应变慢。

## 许可证

AFTD 以 [MIT 许可证](LICENSE)发布。从其他项目导入的 Lean 模块保留各自的许可证和版权声明，
写在每个模块的文件头里，大多是 [Apache-2.0](LICENSES/Apache-2.0.txt)。
