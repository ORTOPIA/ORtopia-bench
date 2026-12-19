"""Resource settings shared by the Lean 4.8 judges and replay commands."""
import os


# For these two Lean options, zero disables the deterministic heartbeat cutoff.
LEAN_OPTIONS = ("-DmaxHeartbeats=0", "-DsynthInstance.maxHeartbeats=0")


def timeout_seconds(override=None):
    """Per Lean subprocess. Zero requests an unlimited wait."""
    if override is None:
        try:
            seconds = int(os.environ.get("RCO_LEAN_TIMEOUT_SECONDS", "0"))
        except ValueError:
            raise ValueError("RCO_LEAN_TIMEOUT_SECONDS must be a nonnegative integer") from None
    else:
        seconds = override
    if seconds < 0:
        raise ValueError("Lean timeout cannot be negative")
    return seconds or None
