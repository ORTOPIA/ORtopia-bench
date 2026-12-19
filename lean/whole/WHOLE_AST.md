# 整模参评格式 whole-model-1

可以直接在仓库或评测包根目录使用本地命令。第一条导出无符号题面和公开字段。第二条另存包含评测范围的完整契约，供评测者核对。第三条用[随附的 P0543 模型](examples/P0543.json)检查环境。评测自己的模型时，把示例路径换成生成的 UTF-8 JSON 文件。

```bash
python3 lean/evaluate.py P0543 --input --lang zh --out input.json
python3 lean/evaluation/meaning_pilot/judge.py P0543 --contract > contract.json
python3 lean/evaluate.py P0543 lean/whole/examples/P0543.json
```

也可通过[本地 HTTP 接口](../evaluation/meaning_pilot/README.md)使用 `GET /v1/problems/{题号}/contract` 读取字段，使用 `POST /v1/problems/{题号}/evaluate` 评测同一份 JSON。每个候选独立定义自己的数据域、可行性、业务输出和目标值，一次提交可以覆盖任意数量的约束。

| 顶层字段 | 含义 |
|---|---|
| `version` | 固定字符串 `whole-model-1` |
| `sense` | `"min"`、`"max"`，或 `["if", 参数条件, 成立时方向, 否则方向]` |
| `accepts` | 参数与输入必须满足的条件，结果为命题 |
| `feasible` | 给定参数、输入和内部决策后，所有约束共同定义的可行性命题 |
| `value` | 候选目标函数在该决策上的值，结果具有本题公开目标值类型 |
| `raw_type` | 可选。候选的内部决策类型，可以依赖业务参数和输入，默认采用公开 `"Plan"` |
| `observe` | 可选。从内部决策计算公开业务输出，默认 `["raw"]`。有辅助变量时可在这里投影出去 |
| `bindings` | 可选。将参评者自选的字段名对应到题目公开坐标 |

也可以用一个 `formulas` 数组提交每条公式和中文或英文含义，以此替代 `accepts`、`feasible`、`value` 三个字段。每项含 `kind`、`meaning`、`expr`，可选本地唯一的 `id`。所有 `input` 项取合取作为数据域，所有 `constraint` 项取合取作为可行性，两类都允许为空，空合取为真。恰好一项 `objective` 给出目标表达式。例如下面是一段约束及其业务说明。

```json
{"kind":"constraint","id":"nonnegative-stock","meaning":"库存不能为负",
 "expr":["le",0,["field",["raw"],"stock"]]}
```

同一条约束可以拆为多项，也可以在一个 `expr` 内写合取。文字帮助读者复核提交，数学含义由 `expr` 确定。评分始终比较完整模型，提交时无须给出标准答案的公式编号。

公开契约中的 `coordinates.observation` 说明最终比较哪些业务量。记录类型列出具名字段，变体类型列出构造器，乘积类型按顺序列出各分量类型和读取路径。例如 `["snd","fst"]` 表示先取右侧，再取其左侧分量。十道试点题同时提供原始决策类型 `decision_type`、业务字段的中文别名和可直接复用的坐标转换 AST `observe_from_decision`。例如 P0007 的公开输出第一项是按货物和路径索引的选择量，给定输入不允许的路径按 0 报告，第二项是各弧的启用量。该选择量的 `mask.axes=[0,1]` 表示使用本分量第 0、1 个索引读取输入掩码。P0427 第二个输出按批次与样本的成员关系屏蔽无效坐标。采用不同内部决策表示时，可以据此构建自己的 `observe`。

### 例子

[P0450 完整提交](examples/P0450.json)描述一个有限期收益管理模型。它把航段数量命名为 `channels`、库存上限命名为 `limit`，将二者分别绑定到公开参数 `WholeReference.Parameter.legs` 和公开输入 `WholeReference.Input.capacity`。模型对时期、库存向量和可售商品集合全称量化。每个选择集合下的收入由一项有限求和计算。候选将业务输出定义为其全部价格与常数决策，并在初始库存上计算目标值。该文件可以直接作为 HTTP 请求体提交。

例如下面的子式表示对每个航段 `i`，给定的库存向量 `stock` 在 `i` 上的值不超过输入容量。局部符号 `stock` 由文件中的外层量词引入。

```json
["forall", "i", ["Fin", ["field", ["parameter"], "channels"]],
  ["le",
    ["app", ["var", "stock"], ["var", "i"]],
    ["app", ["field", ["input"], "limit"], ["var", "i"]]]]
```

`bindings` 中一个条目可以是公开投影的全名，或者取形如 `{"meaning":"extra periods","owner":"WholeReference.Parameter"}` 的对象。匹配程序对本题已登记的字段名及别名作 Unicode 规范化、忽略大小写和分词标点，仅在目标唯一时自动绑定。需要区别同名字段时可以指定所有者 `owner`。坐标表中的 `aliases` 列出该题可直接匹配的措辞，部分字段含已登记的中文别名。使用明确的 `coordinate` 可以消除歧义。索引换序由参评 AST 中的函数应用、量词或公开输出投影表达。Lean 负责检查投影对应的结构类型、函数的各索引类型和最终公式。两个轴若具有同一 Lean 类型，交换实参可能仍然类型正确，此时其语义由整模命题检验。

### 表达式与类型

表达式是 JSON 整数或前缀数组。字符串可以作为局部标识、类型名、坐标名或运算符。表达式中不存在可执行的 Lean 或 Python 字符串。整数绝对值上限为 10¹²，实数有理常数使用 `["rat", 分子, 正分母]`。命题常量写 `["true"]`、`["false"]`，布尔值写 `["boolTrue"]`、`["boolFalse"]`。参数、输入和内部决策分别是 `["parameter"]`、`["input"]`、`["raw"]`。

| 形式 | 语义 |
|---|---|
| `["field", 对象, 本地名或完整坐标]`、`["var", 局部名]`、`["app", 函数, 实参, …]` | 取字段、取局部量、按顺序应用函数 |
| `["forall" 或 "exists" 或 "lambda", 名, 类型, 主体]` | 全称量词、存在量词或函数。局部名只在主体中有效 |
| `["sum" 或 "prod", 名, 有限类型, 主体]` | 对整个有限类型求和或求积 |
| `["sumIn" 或 "prodIn", 名, 元素类型, 有限集合, 主体]` | 对给定有限集合求和或求积 |
| `["and", 条件1, 条件2, …]`、`["or", …]` | 合取与析取。另有一元 `not` 和二元 `implies`、`iff` |
| `eq, ne, lt, le, gt, ge, add, sub, mul, min, max, powNat` | 常见二元比较与运算。目标数域由类型确定，如自然数减法按截断减法解释 |
| `["div", 分子, 非零整数字面量]`、`["divTotal", 分子, 分母]` | 除法。后者显式采用对应 Lean 数域的全定义除法，例如实数除以零取零；有定义域前提的模型可在 `accepts` 或 `feasible` 中声明 |
| `["as", 类型, 项]`、`["cast", 类型, 项]` | 标注类型、按 Lean 已有的强制转换换型 |
| `["if", 条件, 成立值, 否则值]`、`["let", 名, 类型, 定义, 主体]` | 条件选择、局部命名 |
| `["tuple", 各字段值…]`、`pair, fst, snd` | 根据预期类型构造记录或元组，构造或拆解二元组 |
| `["constructor", 构造器全名, 实参…]`、`["match", 被匹配项, [构造器全名, [局部名…], 主体], …]` | 在本题公布的业务变体上构造和分情况。Lean 检查模式的完备性 |
| `["finNextOr", 函数, 当前有限索引, 总长度, 末端值]` | 若后一索引仍在范围内，则取后一项，否则采用末端值 |
| `["natFold", 累加器类型, 零处值, 步进函数, 自然数]`、`["foldr", 步进函数, 基值, 列表]` | 自然数和列表上的结构递推。步进函数可嵌套 lambda，累加器可以是函数 |
| `mem, subset, union, inter, filter, image, card, listToFinset, nodup, length` | 集合、有限集合和列表运算 |
| `range, setOf, sSup, sInf, tsum, abs, sqrtTotal, exp` | 映射的值域、谓词定义的集合、上下确界、无穷和与实数运算。采用 mathlib 的定义和边界约定 |
| `["integral" 或 "lintegral", 名, 类型, 测度, 主体]` | 给定测度的积分或下积分 |
| `["orderedSum", n, 函数]` | 按索引次序从零累加的有限和，可在原十题的抽象标量域中使用 |

常用类型包括 `"Parameter"`、`"Input"`、`"Plan"`、`"Value"`、`"Nat"`、`"Int"`、`"Rat"`、`"Real"`、`"Prop"`、`"Bool"`、`"Unit"`。组合类型包括 `["Fin", 上界表达式]`、`["arrow", 定义域, 值域]`、`["pairType", A, B]`、`["sumType", A, B]`，以及 `["List" 或 "Option" 或 "Finset" 或 "Set" 或 "Multiset", 元素类型]`。依赖函数用 `["piType", 局部名, 参数类型, 返回类型]`，子类型用 `["subtype", 局部名, 基类型, 谓词主体]`，公开命名类型用 `["coordType", 本题类型全名, 参数表达式…]`。完整算子白名单位于 [general_terms.py](general_terms.py)。

接口会拒绝未知运算、越作用域的变量以及 Lean 类型错误。合法提交可收到整模等价证书、不等价证书或证明未决。P0462 分别对题目公布的两种分配口径进行比较。某题有可用接口表示可接收并验证候选，任何等价或不等价的成绩都需要真实提交并取得相应证书。

## 对既有 formula-meaning-1 提交的复核

向同一评测端点提交原始 JSON 即可使用原生公式入口。检查器按声明读取输入、决策、带父集合的索引、可行域和目标。题目接口的 `accepted_input_formats` 列出可读取的格式，`submission_formats` 列出直接进入原整模证明器的格式。返回记录保留原稿摘要。具有已核对坐标映射的提交可转换为 Lean 整模检查器的输入。精确的有限反例和逐项符号证明分别标记为 `finite-mathematical-counterexample` 和 `symbolic-whole-proof`。每份反例记录说明差异出现在输入域还是业务方案。`conditional-symbolic-match` 附有已证部分和仍需满足的输入前提，整模成绩保留为 `not-graded`。尚缺证明的提交保留 `native-needs-proof` 及待对应的字段。

在已知有限赋值上逐行回放原稿，可以从仓库根目录运行以下命令。

```bash
python lean/whole/native_case.py formulation.json finite_case.json
```

`finite_case.json` 有三个字段。`axes` 将每个轴映射到有序数值标签。`fields` 按提交中各字段声明的轴序给出完整数组，标量直接给值。`subsets` 是父子关系表。每项含 `axis`、`parent_axis` 和 `members`，依父轴次序列出各子集合的元素标签。有理数可写成字符串，如 `"1/3"`。返回结果逐行列出真假和目标值，未定义值记为 `null`。有限回放记录该赋值上的表现。整模通过需要独立证书。

## 对公式重构给出整模证书

公开评测端点会把提交的输入条件、约束和目标编译成 Lean 定义。坐标表绑定业务含义、数据类型和索引顺序，本地变量名和约束排列可以变化。对 P0045、P0062、P0063、P0176、P0414，证明器尝试构造双向映射。对任意合法输入，每个可行方案都要在另一模型中找到相同的业务决策和目标值。对任意输入表再检查端点唯一性、群体名册计数和候选枢纽的可嵌入性。分式还需证明在实际执行该表达式的范围内分母非零。对 P0201、P0274，证明器还会尝试用具体输入区分两个模型。

目标也可以由一个独立实数决策表示。当其唯一用途是目标和一条精确定义等式时，检查器用 `NativeTransfer.objectiveGraph_iff` 将该表示与直接目标连接起来。检查器将原提交摘要、完整命题、生成的 Lean 源码摘要及辅助证明名写入回执。复核单个提交可运行下列命令（从仓库根目录运行，Lean 4.8.0 和 mathlib 按项目说明配置）。

```bash
PYTHONPATH=lean:lean/evaluation/meaning_pilot python - P0176 formulation.json <<'PY'
import json, os, sys
from pathlib import Path
import judge
from whole import native_kernel

pid, filename = sys.argv[1:]
out = Path("lean-receipt")
out.mkdir(exist_ok=True)
raw = Path(filename).read_bytes()
result = judge.evaluate(pid, raw, os.environ["LEAN_BIN"])
if result.get("stage") == "lean-native-transfer":
    native_kernel.check(pid, json.loads(raw), judge.problem_folders()[pid],
                        os.environ["LEAN_BIN"], artifact_dir=out)
(out / (pid + ".json")).write_text(json.dumps(result, ensure_ascii=False, indent=2), encoding="utf-8")
PY
```

`lean-native-transfer` 表示整模定理或反例已通过 Lean 并完成公理审计。设置 `RCO_NATIVE_DIRECTION_AUDIT=1` 后，仍缺整模证书的原生公式可在 `native.lean_direction` 查看优化方向的单独证明。方向一致只完成一项义务。用 `python lean/whole/test_native_kernel.py` 可检查目标定义、字段绑定和宿主机反例。

### 子集、平方锥和概率辅助量

P0429 将可改造节点枚举为稠密节点表的一个子集。检查器证明限制到子集和在子集外补零互为逆映射，并对任意掩码核验节点预算和关联路段约束。P0310 按父组解释 `sumIn`、`allIn` 和 `someIn`，核验每个受灾区域有且只有一个归属，再证明分组求和、零需求组的配送量及归一化得分。

P0074 的备选配置集合和收益水平集合按实际允许值量化，集合可以无限。将二阶锥平方时，证明器同时检查右端非负和平方和上界，并保留样本目标的均值。P0111 的证明可区分两种情况。若司机和订单的集合都非空，`legalWindowTransfer` 证明，每张菜单对应一组由菜单唯一确定的概率，双向保持期望匹配数。整模另外比较输入域，若提交接受原题排除的空窗口，整模不等价。若提交本身用约束排除了空窗口，证明器尝试给出不附加前提的等价证书。一个独立的空窗口反例也可单独成立，对应回执的 `proof_scope` 为 `input-domain`。
