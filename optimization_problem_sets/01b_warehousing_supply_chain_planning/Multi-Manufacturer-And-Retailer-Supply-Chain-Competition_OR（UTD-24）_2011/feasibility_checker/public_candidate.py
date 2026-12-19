"""Read a P0475 submission in the repository's solution envelope."""

class InvalidEnvelope(ValueError):
    category = "format_error"


def normalize(packet, instance, scratch):
    s = packet.get("solution")
    if type(s) is not dict:
        raise InvalidEnvelope("Missing market submission")
    if set(s) == {"price", "shares"}:
        return {"decisions": s}
    keys = {"price_ticks", "slope_ticks", "cost_ticks", "scale"}
    if set(s) not in (keys, keys | {"rule"}) or ("rule" in s and type(s["rule"]) is not str):
        raise InvalidEnvelope("Invalid clearing certificate fields")
    return {"decisions": {k: s[k] for k in keys}}
