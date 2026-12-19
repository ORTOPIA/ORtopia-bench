"""Read a P0475 submission in the repository's solution envelope."""

class InvalidEnvelope(ValueError):
    category = "format_error"


def normalize(packet, instance, scratch):
    solution = packet.get("solution")
    if not isinstance(solution, dict) or set(solution) != {"price", "shares"}:
        raise InvalidEnvelope(
            "The registered checker requires the price tick and the manufacturers' shares "
            "as price and shares. A continuous clearing-price interval cannot be "
            "converted to these decisions without changing the submission."
        )
    return {"decisions": solution}
