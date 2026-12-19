"""Normalize structured submissions on the original benchmark axes."""

import json


def key(*values):
    return json.dumps(values, separators=(",", ":"), ensure_ascii=True)


def branch_dispatch(values):
    result = {}

    def store(label, f, indices, value):
        token = key(*label, f, *indices)
        if token in result:
            raise ValueError("duplicate " + token)
        result[token] = value

    for case, stage in [(None, values["base"]), *values["contingencies"].items()]:
        label = ["base"] if case is None else ["contingency", case]
        for family, block in stage.items():

            def put(f, idx, v):
                store(label, f, idx, v)

            if family in ("v", "theta", "b_CS", "p", "q", "p_g", "q_g", "c_g"):
                name = {"p_g": "p", "q_g": "q", "c_g": "c"}.get(family, family)
                for i, v in block.items():
                    put(name, [i], v)
            elif family in ("c_sigma", "Delta"):
                put(family, [], block)
            elif family == "t_gh":
                for i, z in block.items():
                    for j, v in z.items():
                        put("t", [i, int(j)], v)
            elif family in ("line_flows", "transformer_flows"):
                for i, z in block.items():
                    for lab, v in z.items():
                        put(family.split("_")[0] + "_" + lab.replace("_", ""), [i], v)
            elif family in ("bus_slack", "sigma_bus", "bus_slack_segments", "sigma_bus_segments"):
                for i, z in block.items():
                    for lab, v in z.items():
                        if family.endswith("segments"):
                            for j, n in enumerate(v, 1):
                                put("sigma_bus_" + lab + "_segment", [i, j], n)
                        else:
                            put("sigma_bus_" + lab, [i], v)
            elif family.startswith(
                ("sigma_line", "sigma_transformer", "line_slack", "transformer_slack")
            ):
                name = "sigma_" + ("line" if "line" in family else "transformer") + "_S"
                for i, v in block.items():
                    if family.endswith("segments"):
                        for j, n in enumerate(v, 1):
                            put(name + "_segment", [i, j], n)
                    else:
                        put(name, [i], v)
            else:
                raise ValueError("unknown AC field " + family)
    return result
