# 安装与使用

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

# 每日研究循环：读论文 → 提问题转 Lean → 证明 → 解释 → 更新网站（见 daily-loop.md）
python3 -m aftd daily
python3 -m aftd daily --no-publish           # 不提交、不更新网站
python3 -m aftd daily --phase read           # 分阶段：read / prove / publish / report
python3 -m aftd add spec.json --daily        # 外部写好的命题/证明，经 Lean 检查后入库
python3 -m aftd import spec.json --estimate  # 别人写的 Lean 证明：先估算（不跑 Lean）
python3 -m aftd import spec.json             # 再在本地编译，过了才入库（见 importing.md）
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

# 把证明讲成人话（见 daily-loop.md）
python3 -m aftd interpret --name self_halting_problem_undecidable
python3 -m aftd interpret --domain tcs --write --lang 简体中文
# 只跑 Lean、不调模型：补齐每条定理每个 tactic 前后的目标（网站的证明步进器用）
python3 -m aftd trace --dry-run             # 看要补哪些
python3 -m aftd trace --workers 3           # 可中断、可续跑；--retry-failed 重试失败的

# 导出
python3 -m aftd export --out export/kb.md
python3 scripts/board.py --out board.html # 成果展示板（含致谢），见下文"展示板与致谢"
python3 scripts/publish.py                # 发布到公开仓库 aftd-platform，见 public-site.md
python3 scripts/dag_page.py --out dag.html
python3 -m aftd graph --out kb.dot && dot -Tsvg kb.dot -o kb.svg
python3 -m aftd verify                    # 用 lake build 完整离线复验（慢）
```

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

## 展示板与致谢

`scripts/board.py` 把所有**已机器验证**的声明渲染成一张自包含的 HTML 页面：按
domain → topic 分组，可搜索、可按 theorem/definition/资助人筛选，每条都能展开看
Lean 源码和 `#print axioms` 的结果。这是给"不会逐行读 Lean 的人"看的那一版
（`aftd export` 是同样内容的 Markdown，`scripts/dag_page.py` 是依赖图）。

```bash
python3 scripts/board.py --out board.html
```

谁出的钱写在 `funding.json` 里（照着 `scripts/funding.example.json` 抄，放在根目录，`at` 是到账日期）：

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
没有 `funding.json` 或它为空时整个致谢区块不出现，页面照常可用。

核对这套账的单元测试在 `tests/test_board.py`（秒级，不需要 Lean / API key）。
