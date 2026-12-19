"""Normalize structured submissions on the original benchmark axes."""

import re


def polar_dispatch(data, values):
    flat = {}

    def add(f, i, k, v):
        token = (f, i, k)
        if token in flat:
            raise ValueError("duplicate " + str(token))
        flat[token] = v

    if "v" in values:
        for f, block in values.items():
            if f == "delta":
                for k, v in block.items():
                    add("delta", "", k, v)
            else:
                for i, states in block.items():
                    for k, v in states.items():
                        add(f, i, k, v)
    else:
        for name, v in values.items():
            match = re.fullmatch(r"(\w+)\[([^\]]+)\]", name)
            if not match:
                raise ValueError(name)
            f = match[1]
            idx = match[2].split(",")
            k = idx[-1]
            if len(idx) == 1 and f == "delta":
                add(f, "", k, v)
                continue
            if len(idx) == 3:
                if idx[1] not in ("o", "d") or f not in ("p", "q", "sigma"):
                    raise ValueError(name)
                f = (f + "_e_" if f in ("p", "q") else "sigma_") + idx[1]
            elif len(idx) == 2:
                f = {"p": "p_g", "q": "q_g", "sigmaP": "sigma_P", "sigmaQ": "sigma_Q"}.get(f, f)
            else:
                raise ValueError(name)
            add(f, idx[0], k, v)
    out = {}
    for k in ["0", *data["sets"]["K"]]:

        def vector(name, ids):
            return {i: flat.pop((name, i, k)) for i in ids}

        state = {
            name: vector(name, data["sets"]["N"])
            for name in ("v", "theta", "b", "sigma_P", "sigma_Q")
        }
        for name in ("p", "q"):
            state[name] = vector(name + "_g", data["sets"]["G"])
        state["flow"] = {
            i: [flat.pop((f, i, k)) for f in ("p_e_o", "q_e_o", "p_e_d", "q_e_d")]
            for i in data["sets"]["E"]
        }
        state["overload"] = {
            i: [flat.pop((f, i, k)) for f in ("sigma_o", "sigma_d")]
            for i in data["online"]["lines"][k]
        }
        if k != "0":
            g = data["online"]["generators"][k]
            b = {data["connections"]["generator_bus"][i] for i in g}
            state["delta"] = flat.pop(("delta", "", k))
            for f in ("rho_plus", "rho_minus"):
                state[f] = vector(f, g)
            for f in ("nu_plus", "nu_minus"):
                state[f] = vector(f, b)
        out[k] = state
    extra = {a: v for a, v in flat.items() if v != 0}
    return out, extra
