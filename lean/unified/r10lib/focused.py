"""Second-pass witness data for properties that uniform scalar tests cannot satisfy."""

options = {
    "P0004": {"owner": "fun _ => ⟨0,by decide⟩", "slack": "(1/2)", "deadline": "12"},
    "P0081": {
        "timePenalty": "fun b => if b then 2 else 1",
        "riderPenalty": "fun b => if b then 2 else 1",
    },
    "P0104": {},
    "P0123": {
        "origin": "fun _ _ => ⟨0,by decide⟩",
        "destination": "fun _ _ => ⟨1,by decide⟩",
        "arrives": "fun _ _ => 1",
    },
    "P0158": {
        "shortStart": "fun _ => ⟨0,by decide⟩",
        "shortEnd": "fun _ => ⟨1,by decide⟩",
        "beginPeriod": "fun _ => 0",
        "endPeriod": "fun _ => 1",
    },
    "P0160": {
        "allowed": "fun i j => decide (i.val < j.val)",
        "travelTime": "fun _ _ _ => 0",
        "travelDistance": "fun _ _ _ => 0",
        "expectedEnergy": "fun _ _ _ => 0",
        "service": "fun _ => 0",
        "demand": "fun _ => 0",
    },
    "P0161": {"minFlight": "1", "flightTime": "fun _ _ => 1"},
    "P0189": {
        "roadArc": "fun i j => decide (i.val < j.val)",
        "roadTime": "fun _ _ => 0",
    },
    "P0191": {
        "depot": "⟨0,by decide⟩",
        "terminal": "⟨1,by decide⟩",
        "customerNode": "fun _ => ⟨2,by decide⟩",
    },
    "P0360": {"levels": "fun _ => 1"},
    "P0412": {
        "arrival": "fun _ _ _ _ => 0",
        "fraction": "fun _ _ _ _ => 0",
        "alightFraction": "fun _ _ _ => 1",
    },
    "P0415": {"changeTime": "fun t => (t.val:ℝ) + 1"},
    "P0435": {"connectivity": "fun _ => .finite 0"},
    "P0459": {
        "drive": "fun i j => if i=j then 0 else 1",
        "waitTime": "1",
        "probability": "fun _ => 1",
    },
    "P0463": {"firstCapacity": "2", "secondCapacity": "1"},
    "P0466": {
        "rate": "1",
        "lower": "0",
        "upper": "1",
        "density": "fun _ => 1",
        "inverse": "fun t => t",
    },
    "P0491": {"discount": "(1/2)"},
    "P0538": {
        "Hist": "Nat",
        "initial": "fun _ => 1",
        "emptyHist": "0",
        "appendPair": "fun h _ _ => h+1",
    },
}


def preset(k, n, t, kind, seed, default):
    if seed < 2:
        return default
    if kind != "plan" and (v := options.get(k, {}).get(n)):
        return v
    if kind == "dimension" and k in ("P0161",) and n == "nodes":
        return "2"
    if kind == "dimension" and k == "P0435" and n == "vertices":
        return "1"
    if kind == "input" and t.endswith("Tariff") and k == "P0104":
        return default[: default.find("(by first")] + "⟨(1,0),[]⟩"
    if kind == "input" and default.endswith("Fin.elim0 (by assumption))"):
        return default.replace(
            "(by first | exact 0",
            "(by first | exact ⟨0,by decide⟩ | exact (0,0) | exact 0",
        )
    return default


def focus(k, src):
    if k not in options:
        return src
    return src.replace("norm_num [m,a,", "norm_num [m,a,ExistsUnique, StrictMono, ").replace(
        "simp [m,a,", "simp [m,a,ExistsUnique, StrictMono, "
    )
