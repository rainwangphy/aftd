# 设计

## 几个 agent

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
小时。见 [daily-loop.md](daily-loop.md)。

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
细节见 [papers/README.md](../../papers/README.md)。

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
