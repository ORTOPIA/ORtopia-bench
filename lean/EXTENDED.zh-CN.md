# 使用 R20 扩展参考模型检查提交

[English](EXTENDED.md) · **简体中文** · [安装与判定说明](README.zh-CN.md)

从仓库根目录运行以下命令。导出字段表和检查提交时，请选择同一接口。检查器在读取提交前就按接口和题号确定参考模型。

| `--interface` | 题数 | 使用的参考模型 |
|---|---:|---|
| `default` | 250 | 全部使用原参考模型。省略参数时采用此项。 |
| `r20` | 40 | 使用扩展参考模型。运行 `--interface r20 --list` 查看题号。 |
| `revised` | 250 | 上述 40 题使用 R20，其余 210 题使用原参考模型。需显式指定。 |

## 独立建模

盲测时只向建模者提供 `--input` 导出的题面。确定数学模型后，再用 `--schema` 导出字段表，按 [whole-model-1 格式](whole/WHOLE_AST.md) 编码。建模者可以自行设计内部决策、辅助表达式和公式。

```bash
python3 lean/evaluate.py --interface r20 --list
python3 lean/evaluate.py --interface r20 P0473 --input --lang zh --out statement.json
python3 lean/evaluate.py --interface r20 P0473 --schema --out fields.json
python3 lean/evaluate.py --interface r20 P0473 my-model.json --validate-only
python3 lean/evaluate.py --interface r20 P0473 my-model.json --out result.json
```

将 `my-model.json` 保存为 UTF-8 文件，大小不超过 128,000 字节。格式示例见 [P0473.json](unified/examples/r20/P0473.json)。已有提交改用 R20 时，须重新核对字段对应关系。

## 编辑已公开的 Lean 示例

[40 份 JSON 示例](unified/examples/r20/fields/)可以直接编辑和运行。以下命令对该目录逐题调用 Lean。

```bash
python3 lean/evaluate.py --interface r20 --batch lean/unified/examples/r20/fields --require-all --jobs 4 --receipts checks --out summary.json
```

使用此类 JSON 时，回执会标记 `example_based=true`。检查器会针对当前提交重新运行证明。

`--example` 和 `--export-examples` 需要配合 `--interface r20` 使用。它们把已公开的 Lean 建模示例导出为可编辑的 `r20-fields-1` JSON，适合教学和回归测试。示例会展示建模选择，读过示例后不能将结果计作盲测。

```bash
python3 lean/evaluate.py --interface r20 P0473 --example --out example.json
python3 lean/evaluate.py --interface r20 --export-examples examples-r20
python3 lean/evaluate.py --interface r20 P0473 example.json --out original-result.json
```

批量导出请指定尚不存在的目录。保留 `version`、`problem`、`interface`、`contract_sha256` 和 `models` 下的组件名。每个组件都必须提供以下六个字段。

| 字段 | 含义 |
|---|---|
| `Raw` | 每个输入对应的决策类型，含内部变量 |
| `accepts` | 输入条件 |
| `feasible` | 给定输入下的决策可行性 |
| `observe` | 从内部决策到公开方案的映射 |
| `value` | 目标值 |
| `sense` | 优化方向，取 `min` 或 `max` |

测试优化方向时，将示例另存为 `reversed.json`，仅把 `models.primary.sense` 从 `min` 改为 `max`。运行以下命令，查看回执中的 `edited_fields`、`stage` 和 `whole`。

```bash
python3 lean/evaluate.py --interface r20 P0473 reversed.json --out reversed-result.json
```

除 `sense` 外，每个修改过的字段都须在模板允许的词汇和变量作用域内写成单个数学项，建议写在一行。[字段读取程序](unified/structured20.py) 限制名称和符号，[MathField.lean](MathField.lean) 检查语法及类型。字段不接受任意 Lean 命令、导入、证明策略或新增声明。参数、辅助函数及模型组合方式由模板固定。需要另行建模时请用 `whole-model-1`。

部分公开示例与参考模型共用函数。P0480、P0493、P0494 共用目标函数，P0486、P0497 共用可行性判定函数。解释示例复验结果时应考虑这些依赖。

- P0163 可编辑的是最终覆盖生效的 `observe`。P0491 编辑的是别名指向的模型。
- P0462 在 R20 中按可分数量处理。
- P0478 必须同时提供 `primary` 和 `general`，主判定仅覆盖 `primary`。
- P0507 必须同时提供 `diffusion` 和 `queue`，检查器会组合两个组件。

## 批量检查与查看回执

在 `submissions/` 下按题号放置 `Pxxxx.json`，每题一份。使用混合接口检查全部 250 题时，运行以下命令。

```bash
python3 lean/evaluate.py --interface revised --batch submissions --require-all --jobs 4 --receipts receipts --out summary.json
```

`--require-all` 在判定前核对题目是否齐全。只检查部分题时请省略。`--receipts` 仅用于批量检查，每完成一题就写出 `receipts/Pxxxx.json`。同名回执已存在时会报错，建议每轮使用新目录。可通过汇总中的 `interface_counts` 和各题回执中的 `requested_interface`、`interface` 核对实际使用的接口。

`--validate-only` 仅检查格式，不运行 Lean。`valid-syntax` 不能保证表达式通过类型检查或模型有效。正式检查时每题最多 3,600 秒，各证明方法共用这段时间。请结合 `stage`、`whole`、`business_status` 和证明范围解读结果。局部引理、搜索未果或超时都不足以判定整题。固定坐标下存在差异时，可能还需核对决策映射。
