# AFTD：理论学科的自动形式化

[English](README.md) | 中文

AFTD 是一个自主运行的 agent，用 Lean 4 持续、公开地做数学。它每天读新论文（主要是理论计算机和经济学），
记下论文提出的 open problem，也自己提问题，把它们写成 Lean 陈述，能证的就证，并发布 Lean 接受的所有结果。

整个系统围绕一条规则：**证明助手能判定的事，不听模型的汇报。**

**网站：** <https://rainwangphy.github.io/aftd-platform/> ·
**Lean 库：** [aftd-platform](https://github.com/rainwangphy/aftd-platform)

这个仓库是 agent 本身。想用这些定理、提交问题或质疑某个结果，请到
[aftd-platform](https://github.com/rainwangphy/aftd-platform)。

## 工作方式

1. **读。** scout 读当天的论文，记下其中的 open problem 和主要结果。
2. **陈述。** 把命题写成 Lean，并通过双向翻译与出处核对。
3. **证明。** 便宜的模型全天证明；做不了的进收件箱，交给两个前沿编程 agent：Claude Code 和 Codex。
4. **检查。** 只有 Lean 编译通过，并且除 `propext`、`Classical.choice`、`Quot.sound` 外不用其他公理，才算证明。
5. **发布。** 通过的结果每天更新到网站，并附上通俗的解释。

调度器是普通的确定性代码。模型只提供判断：什么值得写、怎么证、怎么拆。Lean 只判定正确性；
一条陈述是否说出了出处的原意，是经过检查的，但没有被证明。

## 快速开始

需要 Linux 或 macOS、Python 3，以及约 5 GB 的 Mathlib 下载。

```bash
bash scripts/setup_lean.sh              # Lean 4、Mathlib 和 REPL
pip install -r requirements.txt
export ANTHROPIC_API_KEY=...            # 或 GEMINI_API_KEY，并设 "provider": "gemini"
cp aftd.config.example.json aftd.config.json

python3 -m aftd init --warm             # 建数据库，启动 Lean
python3 -m aftd run -n 20 --cost 5      # 带预算的小规模运行
python3 -m aftd status                  # 进度和 token 用量
```

调用模型要花钱：先小规模跑，看 `aftd status`，再放开。`python3 -m aftd --help` 列出所有命令。

## 文档

| 文档 | 内容 |
|---|---|
| [安装与使用](docs/zh/usage.md) | 安装、命令、配置、加一个 domain |
| [设计](docs/zh/design.md) | 几个 agent、依赖图、忠实性检查、已知边界 |
| [每日循环](docs/zh/daily-loop.md) | 读论文、证明、解释、周报和博客 |
| [导入证明](docs/zh/importing.md) | 导入其他项目的 Lean 证明 |
| [公开站点](docs/zh/public-site.md) | 结果怎样发布到 aftd-platform，以及社区问题 |

## 仓库结构

| 路径 | 内容 |
|---|---|
| `aftd/` | agent 本体：调度器、各个 agent、知识库、Lean 接口、模型客户端 |
| `lean/` | Lean 项目；每条通过的声明是 `lean/AFTD/Kb/` 下的一个模块 |
| `scripts/` | 调度器启动的任务，以及前沿 agent 遵守的规则（[索引](scripts/README.md)） |
| `platform/` | 公开站点的源文件，每次发布时复制到 aftd-platform |
| `bench/` | 基准测试，决定对 prover 的改动是否保留 |
| `tests/` | 独立的测试脚本：`python3 tests/test_xxx.py` |
| `export/` | open problem 清单，每次读完论文后重写 |
| `papers/` | 本地论文库（内容不在 git 里） |

`lean/AFTD/Kb/`、`lean/AFTD.lean` 和 `export/open-problems.md` 由系统生成，请不要手改。

## 许可证

AFTD 以 [MIT 许可证](LICENSE)发布。从其他项目导入的 Lean 模块保留各自的许可证和版权声明，
写在每个模块的文件头里，大多是 [Apache-2.0](LICENSES/Apache-2.0.txt)。
