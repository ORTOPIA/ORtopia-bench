"""Scope-sensitive domain theorems. No prior verdict or participant model is an input.

Each proof is elaborated in the same Lean module as the live reference and
submission comparison. The condition identifies the source interpretation
and never changes the direct public-graph verdict.
"""
from hashlib import sha256
from pathlib import Path
import re


# Semantic contracts, not results. The last group still requires data
# restrictions beyond the problem's applicable definitions.
_CONTRACTS = {
    "P0013": ("business-definition", "Stored energy is nonnegative. A nonnegative storage floor suffices."),
    "P0027": ("business-definition", "The source and sink rows of a trip must define a single net balance at each node."),
    "P0028": ("business-definition", "Nonnegative time value and generalized time cost at zero waiting; individual component signs need not be assumed."),
    "P0072": ("stated-valid-bound", "The stated relaxation bounds cover every inactive drive-time row over the independently defined indicator model."),
    "P0160": ("physical-quantities", "Nonnegative battery floor and onboard charging power. Unused power entries may be arbitrary at noncharging sites."),
    "P0179": ("lossless-input-recovery", "Every reference input. The separate prescribed scalar is restored exactly and indexed flight delays are unchanged."),
    "P0189": ("stated-valid-bound", "M bounds the required path times as specified. Schedules transfer both ways with the same routes, late penalties and value; redundant clock and early-time coordinates may change."),
    "P0347": ("physical-quantities", "Self-distance is zero and the distance threshold is nonnegative. The matrix is used unchanged."),
    "P0500": ("formula-domain", "A positive integral rank count and a defined conditional distance exclude rounding and a null conditioning event."),
    "P0009": ("restricted-domain", "Nonnegative continuation totals on each feasible plan suffice. Signed charges can violate this condition."),
    "P0123": ("restricted-domain", "All direct services point forward and feasible timetables are chronological under the original indices."),
    "P0360": ("restricted-domain", "Schedules cannot arrive at the next stop before the current stop. Negative breakpoint entries alone do not preclude equivalence."),
    "P0412": ("restricted-domain", "There is a line, and alighting at the next stop follows boarding at the previous one strictly."),
}
_APPLICABLE = frozenset({
    "business-definition", "physical-quantities", "stated-valid-bound",
    "formula-domain", "lossless-input-recovery",
})
_PINS = {
    "P0009": "125177c98742aa8f66daa531397f77fe8822cf3f70d8b05b0c0f81861d872beb",
    "P0013": "d0ec0ee21d27cf81e2bc984313053425711417039a44bf158a3dc3a7916afd5b",
    "P0027": "ebe96923383e44f5ad9abd5aabceac240d7a5ca4201c4e1d1f2da21ab2b0bd8d",
    "P0028": "b21d8f4f458eb0601ccd3e51a8e2a71b59333eee836df21b58ec61d887b30854",
    "P0072": "1d7440a89621e1a4079df95882c3c669c353ae7275e24a63f8b6387aa98a883f",
    "P0123": "b149308d897e91ef113f9603e9c263160534b312d720bb2bf7faeea99bf3c5e0",
    "P0160": "3c0f9d8812e5f11a7d45dc71386fb3406789003a2fe8a305af53efc7a7af54ed",
    "P0179": "1a29bd350d2573197ad44ce17c6258991341c468955f8e17f313d39f9a0f2eb8",
    "P0189": "e46df4d021c7a2c56bed0b8e4dd416561e9125d72ce05f26ed01004e1e3fc010",
    "P0347": "86e2253016f5a3976fe86e5e8f4b66e0164f200597ec5adb0e2f3317cbc803b7",
    "P0360": "917af50e51768d71b68bb2944661a4fe6bbffee37fb05349352fead3917150f9",
    "P0412": "f49f34873a1b3e1bc6d5d70ba8f5614f45c6ef65e14ba1890ec82f95eb238cf5",
    "P0500": "185ffdff65a3f94b14c483670f545785faae86a87c4d36f2cdc7df3e020c3e16"
}

def supported():
    return frozenset(_CONTRACTS)


def augment(pid, raw):
    if pid not in _CONTRACTS:
        return raw, []
    snippet = (Path(__file__).with_suffix("") / (pid + ".lean")).read_text(encoding="utf8")
    if sha256(snippet.encode()).hexdigest() != _PINS[pid]:
        raise ValueError("Changed domain proof")
    names = re.findall(r"(?m)^#print axioms (Domain36\.\w+)$", snippet)
    if "Domain36.graph" not in names or len(names) != len(set(names)):
        raise ValueError("Ambiguous domain proof")
    return raw + b"\n" + snippet.encode(), names


def classify(receipt):
    """Called after the live audit, model binding and evidence-chain checks."""
    from . import semantic32, templates

    pid = receipt.get("problem")
    check = receipt.get("semantic_check", {})
    if (pid not in _CONTRACTS or receipt.get("interface") != "default"
            or check.get("scope") != "domain-restricted" or check.get("status") != "equivalent"
            or check.get("criterion") != "PlanGraph.Equivalent"
            or check.get("applies_to_submission") is not True or check.get("audited") is not True):
        return None
    try:
        chain = semantic32._chain(pid)
        raw = chain["Repair"]
        base, claim, names = semantic32._base_gate(pid, raw)
        chain["Repair"], extra = augment(pid, base)
    except (OSError, ValueError, KeyError):
        return None
    if (check.get("template_sha256") != templates.digest(raw) or check.get("claim") != claim
            or check.get("theorems") != [*names, *extra]):
        return None
    modules = check.get("module_sha256", {})
    if any(modules.get(key) != templates.digest(src) for key, src in chain.items()):
        return None
    # Formula submissions use a fixed alias-only import of the compiled predicates.
    other = set(modules) - set(chain)
    if other and (pid != "P0347" or other != {"Submission"}
                  or modules["Submission"] != templates.digest(semantic32.PREDICATE_ALIASES)
                  or receipt.get("normalized_sha256") != check.get("compiled_submission_sha256")):
        return None
    scope, condition = _CONTRACTS[pid]
    return dict(scope=scope, condition=condition, certified=scope in _APPLICABLE,
                theorem="Domain36.graph", evidence="semantic_check")
