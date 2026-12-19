# 使用本地 HTTP 接口检查数学模型

按[环境说明](../../README.zh-CN.md)配置 Lean 和 mathlib，在仓库或评测包根目录启动服务。

```bash
python3 lean/evaluation/meaning_pilot/serve.py --port 8765
```

将 `P0543` 替换为题号。在另一终端获取无符号题面，只将 `text` 交给 LLM，让它独立建模并用中文说明各符号和公式的业务含义。

```bash
curl http://127.0.0.1:8765/v1/problems/P0543/statement
```

建模后查询 `coordinates.fields` 中的中文含义和类型。

```bash
curl http://127.0.0.1:8765/v1/problems/P0543/contract
```

按 [AST 格式](../../whole/WHOLE_AST.md)填写 `roots`、`axes`、`bindings` 和 `formulas`，保存为 `model.json`。用同一题号检查。

```bash
curl -H "Content-Type: application/json" --data-binary @model.json http://127.0.0.1:8765/v1/problems/P0543/evaluate
```

| 调用 | 用途 |
| --- | --- |
| `GET /v1/problems` | 读取全部 250 题及其评分范围、格式和标准约定 |
| `GET /v1/problems/{id}` | 查询单题状态 |
| `GET /v1/problems/{id}/statement` | 获取无符号中文题面，可单独供盲测建模使用 |
| `GET /v1/problems/{id}/contract` | 查询参数、输入、公开方案、目标值类型以及可引用的业务字段 |
| `POST /v1/problems/{id}/validate` | 检查提交语法。通用 AST 同时核对公共字段，最终依赖类型由 Lean 检查 |
| `POST /v1/problems/{id}/evaluate` | 对完整提交运行 Lean，返回整模判定 |
| `POST /v1/problems/{id}/resubmit` | 携带退回凭据澄清字段对应，再次评分 |

## 读取结果

| `whole` | 含义 |
| --- | --- |
| `equivalent` | Lean 已核准整模等价证明 |
| `different` | Lean 已核准整模等价命题的反证 |
| `unknown` | 本次证明搜索未得到任一方向的最终判定 |
| `convention-dependent` | 不同业务约定得到相反的已证结论，分别读取 `variants` |
| `not-graded` | 参见 `stage` 获取输入、对齐或环境反馈 |

查看 `contract` 中的 `reference_scope` 了解本题的检查范围。使用 UTF-8 JSON，每份文件最多 128,000 字节。HTTP 422 表示请求内容有误，HTTP 503 表示评测依赖或运行环境异常。收到 `mapping-unresolved` 和 `return_token` 后，保留数学 AST 和已确认的字段对应关系，向 `resubmit` 发送包含 `original`、`revised` 和 `return_token` 的对象。
