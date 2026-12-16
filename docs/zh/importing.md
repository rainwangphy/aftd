# 导入别人写的 Lean 证明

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

## 从 TCSlib 导入

[TCSlib](https://github.com/Shilun-Allan-Li/tcslib)（Apache-2.0）自带 Lean 算出的逐条声明
依赖图 `dep_graph.json`。`scripts/lib_spec.py` 用它为指定的结果取出整条依赖闭包，
按依赖顺序每条声明生成一个 `aftd import` 条目（上下文前缀、`depends_on`、topic、
出处；要的结果和所有定义标 `literature`，其余标 `lemma`；非正式陈述取自 TCSlib 自己的
数据集）。文件没有 `Authors:` 行时，作者取该文件到这个 commit 为止的 git 提交者（只取
名字，注明出自 git 历史）。依赖图来自 `.ilean`，偶尔把引用记到错误的声明上，脚本只保留
Lean 可能允许的依赖（同文件里更早的，或被导入模块里的）。

```bash
git clone https://github.com/Shilun-Allan-Li/tcslib ~/src/tcslib     # 只当数据读
python3 scripts/lib_spec.py ~/src/tcslib names.txt -o tcslib.json  # names.txt：每行一个 Lean 名字
python3 -m aftd import tcslib.json --estimate                        # 不跑 Lean
python3 -m aftd import tcslib.json                                   # 编译、入库
```

spec 里可以给每条加 `"clone": "~/src/tcslib"`，从本地 clone 读文件而不访问 GitHub。
已经入库的条目重跑时跳过，所以失败后改好 spec 重跑即可。
