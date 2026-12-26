# R20 新提交示例

[40 题可编辑示例](fields/) · [中文操作说明](../../../EXTENDED.zh-CN.md) · [English guide](../../../EXTENDED.md)

[P0473.json](P0473.json) 是根据 R20 公开参考模型单独编写的样例。它保留补贴、定价、生产量、销量目标、需求非负以及厂商偏离收益限制。目标为最小化补贴总额。

在解压包根目录执行下列命令。导出的字段按 R20 模型定义，不能直接沿用其他接口的字段表。

```bash
python -B lean/evaluate.py --interface r20 P0473 --schema
python -B lean/evaluate.py --interface r20 P0473 lean/unified/examples/r20/P0473.json --validate-only
python -B lean/evaluate.py --interface r20 P0473 lean/unified/examples/r20/P0473.json
```

`--validate-only` 只检查格式和坐标解析。第三条命令需要 Lean 4.8.0 和配套 Mathlib，会重新编译提交，在 R20 参考输入上检查公开决策、目标和优化方向。可复制样例，只把 `sense` 从 `min` 改成 `max`，再运行第三条命令并把文件路径换成副本路径，测试方向错误能否被区分。

R20 的 `["aeForall", "z", "Real", 测度表达式, 谓词表达式]` 表示谓词在指定测度下几乎处处成立。绑定变量在谓词中通过 `["var", "z"]` 使用。这里要求随机需求在噪声的分布下几乎必然非负。样例按参考模型的输入域检查，未单独收窄需求取值。

回执中的 `interface` 和 `scope` 标出使用的参考模型。换用默认接口时应重新导出字段并独立检查。更换接口不能继承本次结论。
