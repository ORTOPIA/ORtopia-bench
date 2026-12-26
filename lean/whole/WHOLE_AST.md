# 带中文含义的模型 AST

先用[无符号题面独立建模](../README.zh-CN.md)，由参评者自定义符号。建模完成后运行 `python3 lean/evaluate.py P0543 --schema --out schema.json` 获取该题的字段表。把 `P0543` 换成实际题号。

将模型保存为单个 UTF-8 JSON 对象 `model.json`，文件大小不超过 128,000 字节。英文题面也要填写中文含义。完整文件见 [P0543](examples/P0543.json) 和 [P0450](examples/P0450.json)。

## 顶层字段

| 字段 | 填写要求 |
|---|---|
| `version` | 固定为 `"whole-model-1"` |
| `sense` | `"min"`、`"max"` 或 `["if", 参数条件, 成立时方向, 否则方向]` |
| `roots` | 必填。用 `raw` 描述整体决策。直接使用 `parameter`、`input` 或元组分量时，也填写相应中文含义 |
| `axes` | 必填。将本地索引名、集合变量名和其他局部名映射到中文说明，没有时填 `{}` |
| `bindings` | 必填。每个参数、输入、集合或决策字段都用本地名绑定到中文 `meaning`，没有时填 `{}` |
| `formulas` | 必填。列出约束和一个目标函数，可另列输入条件 |
| `raw_type` | 可选。内部决策类型，默认为 `"Plan"` |
| `observe` | 可选。将内部决策投影为公开业务决策，默认为 `["raw"]` |

### 符号及其含义

`schema.json` 中的 `fields` 列出每个字段的中文 `meaning`、可用别名 `aliases` 和类型 `type`。在 `bindings` 中为每个本地名填写相应的中文含义。以下片段来自整数矩阵模型的字段声明。

```json
{
  "roots": {"raw": "待确定的整数矩阵"},
  "axes": {"i": "矩阵行索引", "j": "矩阵列索引"},
  "bindings": {
    "n": {"meaning": "矩阵阶数"},
    "x": {"meaning": "整数矩阵元素"},
    "c": {"meaning": "成本系数"}
  }
}
```

用 `["field", ["raw"], "x"]` 读取本地字段 `x`。`field` 和 `typeField` 均须使用已声明的本地名。只填完整坐标、只给英文名或缺少含义都会被退回。匹配时统一字符宽度、大小写和标点。优先使用字段表中的 `meaning`，也可填写能唯一匹配的已登记中文别名。未匹配或存在歧义时，查看 `submission_feedback` 并澄清相应的 `meaning`。

在 `axes` 中声明所有引入的局部名，包括量词、求和、函数、局部定义及模式分支中的变量。不同含义应使用不同本地名。若有辅助变量，在 `roots` 中说明内部决策及各个直接读取的分量。例如 `["snd", ["fst", ["raw"]]]` 依次读取 `raw`、`raw.fst`、`raw.fst.snd`，分别注明含义。通过 `observe` 指定公开输出，输出结构见 `schema.json` 的 `observation`。如采用其中的 `observe_from_decision`，须将字段替换为本地名，在 `bindings` 中填写中文含义，并在 `axes` 中说明引入的索引。

### 公式及其含义

`formulas` 的每项包含 `kind`、中文 `meaning` 和数学表达式 `expr`，可另填唯一的 `id`。输入条件用 `input`，约束用 `constraint`，目标函数用 `objective`。以下是一条输入条件。

```json
{"kind":"input","meaning":"矩阵阶数为正","expr":["gt",["field",["parameter"],"n"],0]}
```

`formulas` 最多包含 1024 项，且必须恰有一个 `objective`。所有 `constraint` 同时成立才算可行。没有约束时，可行性条件为真。请把限制决策的条件写入 `constraint`。可选的 `input` 用于说明输入假设，不能用它缩小评测范围。

评测器检查中文说明是否齐全，根据字段含义匹配公开坐标，并将表达式转换为 Lean 代码。Lean 不验证自然语言描述与表达式的语义是否一致。

### 有效重构判据

[`PlanGraph.Equivalent`](PlanGraph.lean) 要求优化方向一致。在参考模型的数学条件下，对任一模型的每个可行解，另一模型都必须有一个可行解，使 `observe` 给出相同的公开方案，且 `objective` 的值完全相同。可以引入辅助变量、拆分或合并约束，无需逐条对齐公式或证明输入域一致。每份模型的验证时限为 3600 秒。

### 表达式与类型

表达式是 JSON 整数或前缀数组。字符串可以作为局部标识、类型名或运算符。表达式中不存在可执行的 Lean 或 Python 字符串。整数绝对值上限为 10¹²，实数有理常数使用 `["rat", 分子, 正分母]`。命题常量写 `["true"]`、`["false"]`，布尔值写 `["boolTrue"]`、`["boolFalse"]`。参数、输入和内部决策分别是 `["parameter"]`、`["input"]`、`["raw"]`。

| 形式 | 语义 |
|---|---|
| `["field", 对象, 已声明的本地名]`、`["var", 局部名]`、`["app", 函数, 实参, …]` | 取字段、取局部量、按顺序应用函数 |
| `["forall" 或 "exists" 或 "lambda", 名, 类型, 主体]` | 全称量词、存在量词或函数。局部名只在主体中有效 |
| `["sum" 或 "prod", 名, 有限类型, 主体]` | 对整个有限类型求和或求积 |
| `["sumIn" 或 "prodIn", 名, 元素类型, 有限集合, 主体]` | 对给定有限集合求和或求积 |
| `["and", 条件1, 条件2, …]`、`["or", …]` | 合取与析取。另有一元 `not` 和二元 `implies`、`iff` |
| `eq, ne, lt, le, gt, ge, add, sub, mul, min, max, powNat` | 常见二元比较与运算。目标数域由类型确定，如自然数减法按截断减法解释 |
| `["div", 分子, 非零整数字面量]`、`["divTotal", 分子, 分母]` | 除法。后者显式采用对应 Lean 数域的全定义除法，例如实数除以零取零。若分母非零是对决策的限制，请写入 `constraint` |
| `["as", 类型, 项]`、`["cast", 类型, 项]` | 标注类型、按 Lean 已有的强制转换换型 |
| `["if", 条件, 成立值, 否则值]`、`["let", 名, 类型, 定义, 主体]` | 条件选择、局部命名 |
| `["tuple", 各字段值…]`、`pair, fst, snd` | 根据预期类型构造记录或元组，构造或拆解二元组 |
| `["constructor", 构造器全名, 实参…]`、`["match", 被匹配项, [构造器全名, [局部名…], 主体], …]` | 在本题公布的业务变体上构造和分情况。Lean 检查模式的完备性 |
| `["finNextOr", 函数, 当前有限索引, 总长度, 末端值]` | 若后一索引仍在范围内，则取后一项，否则采用末端值 |
| `["natFold", 累加器类型, 零处值, 步进函数, 自然数]`、`["foldr", 步进函数, 基值, 列表]` | 自然数和列表上的结构递推。步进函数可嵌套 lambda，累加器可以是函数 |
| `mem, subset, union, inter, filter, image, card, listToFinset, nodup, length` | 集合、有限集合和列表运算 |
| `range, setOf, sSup, sInf, tsum, abs, sqrtTotal, exp` | 映射的值域、谓词定义的集合、上下确界、无穷和与实数运算。采用 mathlib 的定义和边界约定 |
| `["integral" 或 "lintegral", 名, 类型, 测度, 主体]` | 给定测度的积分或下积分 |
| `["orderedSum", n, 函数]` | 按索引次序从零累加的有限和，适用于公开类型为抽象标量域的题目 |

常用类型包括 `"Parameter"`、`"Input"`、`"Plan"`、`"Value"`、`"Nat"`、`"Int"`、`"Rat"`、`"Real"`、`"Prop"`、`"Bool"`、`"Unit"`。组合类型包括 `["Fin", 上界表达式]`、`["arrow", 定义域, 值域]`、`["pairType", A, B]`、`["sumType", A, B]`，以及 `["List" 或 "Option" 或 "Finset" 或 "Set" 或 "Multiset", 元素类型]`。依赖函数用 `["piType", 局部名, 参数类型, 返回类型]`，子类型用 `["subtype", 局部名, 基类型, 谓词主体]`，公开命名类型用 `["coordType", 本题类型全名, 参数表达式…]`。完整算子白名单位于 [general_terms.py](general_terms.py)。

接口会拒绝未知运算、超出作用域的变量和 Lean 类型错误。


### P0495 的事件记录

原始决策类型为 `"Plan"`，每条历史的第一项为初始快照时，可将 `["recordedDispatch", ["input"], ["raw"]]` 写作第一条约束。同时将 `observe` 设为 `["dispatchOutput", ["raw"]]`。这两个算子配套使用，不接受用户 Lean 源码。仍须提供其余模型约束和目标。

`recordedDispatch` 从给定初始世界开始，检查每一步的时钟、车辆移动、进出站、步行完成、调车和终止条件。事件及转移基于公开的 TransitReplay 原语。其余提交约束仍逐条检查。`dispatchOutput` 仅移除各历史最前面的初始快照，保留其后事件顺序。只有原模型确实包含相应派单与转移机制时才应使用此表示。
