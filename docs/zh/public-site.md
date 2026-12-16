# 公开站点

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
