"""Forward cyclic subsidy submissions to the bounded numeric reader."""

class InvalidEnvelope(ValueError):
    category = "format_error"


def normalize(packet, instance, scratch):
    if type(packet.get("npz_base64")) is not str:
        raise InvalidEnvelope("Expected encoded subsidy arrays")
    return {"npz_base64": packet["npz_base64"]}
