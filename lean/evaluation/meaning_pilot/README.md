# 整模测评接口

每道题都有一份公开业务接口和一个固定版本的参考模型或条件参考模型。参评者收到无符号题面，生成整份优化模型，再向对应的题号提交 JSON。裁判根据提交中的数学表达式构造候选模型。题号、输入类型、方案中要比较的业务量以及目标值类型由公开接口指定。任意可行解都要保留相同的公开业务决策与精确目标值。

| 调用 | 用途 |
| --- | --- |
| `GET /v1/problems` | 读取全部 206 题及其评分范围、格式和标准约定 |
| `GET /v1/problems/{id}` | 查询单题状态 |
| `GET /v1/problems/{id}/statement` | 获取无符号中文题面，可单独供盲测建模使用 |
| `GET /v1/problems/{id}/contract` | 查询参数、输入、公开方案、目标值类型以及可引用的业务字段 |
| `POST /v1/problems/{id}/validate` | 检查提交语法。通用 AST 同时核对公共字段，旧简写在 evaluate 时对齐字段。最终依赖类型由 Lean 检查 |
| `POST /v1/problems/{id}/evaluate` | 对完整提交运行 Lean，返回整模判定 |
| `POST /v1/problems/{id}/resubmit` | 携带退回凭据澄清字段对应，再次评分 |

## 提交模型

所有题目支持 `whole-model-1`。可以把每项公式写成 `{kind, meaning, expr}`，组为一个 `formulas` 数组，另外提供优化方向。裁判按类别把表达式合成一个模型。也可以直接提交优化方向 `sense`、合法输入谓词 `accepts`、可行方案谓词 `feasible` 及目标函数 `value`。方案默认使用公开类型。若使用辅助变量，可声明自己的 `raw_type`，再用 `observe` 投影出要比较的业务决策。输入、决策和目标由固定类型连接，投影中的各个分量仍须参加双向 Lean 核验。可用 `bindings` 将自己的变量名绑定到契约中的坐标或唯一可识别的别名。[AST 文法与完整正例](../../whole/WHOLE_AST.md)

部分题目还支持 `formula-meaning-1` 简写，清单的 `submission_formats` 会逐题列明。简写使用参评者自己的符号和中文含义。所有 `input` 表达式合并为输入条件，所有 `constraint` 表达式合并为可行域，唯一的 `objective` 表达式决定目标值。字段、轴和类型参与对齐；约束编号、数量、顺序及其与参考公式的配对均不参与评分。[简写提交示例](controls/P0433.json)

## 判定

对每个结构参数，Lean 核验优化方向一致和合法输入域相同。固定任意合法输入，从标准模型任选可行解，须在参评模型中找到一个解，产生相同业务方案及精确目标值。反过来，从参评模型任取可行解，标准模型中也须有这样的解。两个方向允许使用不同的辅助变量。证明覆盖所有这些选择。

| `whole` | 含义 |
| --- | --- |
| `equivalent` | Lean 已核准整模等价证明 |
| `different` | Lean 已核准整模等价命题的反证 |
| `unknown` | 本次证明搜索未得到任一方向的最终判定 |
| `convention-dependent` | 不同业务约定得到相反的已证结论，分别读取 `variants` |
| `not-graded` | 参见 `stage` 获取输入、对齐或环境反馈 |

P0462 对连续交付与整单位交付各给一项判定。两者同为等价或同为不等价时可以给出统一结果。任一约定未决时保留分项结果。其余题目的判定适用于题目状态中公布的参考范围。裁判接入数、取得等价证明的参评模型数和取得反证的参评模型数应分别统计。

整模等价命题量化任意合法输入和可行解。通用接口先尝试证明与快速反证，仍未决时，可对每个参考约定再尝试最多 32 组结构参数、输入和内部决策。回执中的 `additional_counterexamples` 记录实际尝试数。达到配置的时限或资源限制后，回执会给出相应阶段。有限次试探全部失败时保留未决。

## 本地调用

使用 Python 3.10+、Lean 4.8.0 及 mathlib v4.8.0 已编译库。设置 `LEAN_BIN` 和 `RCO_MATHLIB_ROOT`。独立编译的补充 mathlib 模块可以通过 `RCO_WHOLE_LEAN_PATH` 加入。服务端可选用 `RCO_WHOLE_CORE_CACHE` 指向裁判独占的本地缓存目录，复用已编译公共模块。

```sh
python lean/evaluation/meaning_pilot/judge.py P0450 --contract
python lean/evaluation/meaning_pilot/judge.py P0450 lean/whole/examples/P0450.json --out verdict.json
python lean/evaluation/meaning_pilot/serve.py --port 8765
```

启动服务后，可以用示例直接提交一次。

```sh
curl -H "Content-Type: application/json" --data-binary @lean/whole/examples/P0450.json http://127.0.0.1:8765/v1/problems/P0450/evaluate
```

将 UTF-8 JSON 以 `Content-Type: application/json` 提交。单份上限 128000 字节。HTTP 200 返回数学判定或澄清回执，422 表示格式、类型或复交内容有误，503 表示依赖、参考标准或编译时限影响了本次运行；回执带有具体阶段。收到 `mapping-unresolved` 和 `return_token` 后，以包含 `original`、`revised`、`return_token` 的对象复交。复交保留原数学 AST 与已确认的业务对应。可设置 `RCO_RETURN_TOKEN_KEY` 保存跨服务重启的有效凭据。
