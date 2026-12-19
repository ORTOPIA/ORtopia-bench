"""Automatic, kernel-checked comparison of two predicates on the published row coordinates."""

from itertools import chain, combinations, islice, product
import operator
import re
from subprocess import TimeoutExpired

# This is embedded directly in check.py's fresh Lean module, after Standard and
# Candidate have been imported. No Mathlib or separately compiled helper is needed.
AUTO = """namespace RowAuto
private theorem intScaleLe {a b k : Int} (positive : 0 < k) :
    k * a ≤ k * b ↔ a ≤ b :=
  ⟨fun h => Int.le_of_mul_le_mul_left h positive,
   fun h => Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt positive)⟩
private theorem natScaleLe {a b k : Nat} (positive : 0 < k) :
    k * a ≤ k * b ↔ a ≤ b :=
  ⟨fun h => Nat.le_of_mul_le_mul_left h positive, Nat.mul_le_mul_left k⟩
private theorem intScaleLeRight {a b k : Int} (positive : 0 < k) :
    a * k ≤ b * k ↔ a ≤ b := by
  rw [Int.mul_comm a k, Int.mul_comm b k]
  exact intScaleLe positive
private theorem natScaleLeRight {a b k : Nat} (positive : 0 < k) :
    a * k ≤ b * k ↔ a ≤ b := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact natScaleLe positive
private theorem intScaleLt {a b k : Int} (positive : 0 < k) :
    k * a < k * b ↔ a < b :=
  ⟨fun h => Int.lt_of_mul_lt_mul_left h (Int.le_of_lt positive),
   fun h => Int.mul_lt_mul_of_pos_left h positive⟩
private theorem intScaleLtRight {a b k : Int} (positive : 0 < k) :
    a * k < b * k ↔ a < b := by
  rw [Int.mul_comm a k, Int.mul_comm b k]
  exact intScaleLt positive
private theorem natScaleEq {a b k : Nat} (positive : 0 < k) :
    k * a = k * b ↔ a = b :=
  ⟨Nat.eq_of_mul_eq_mul_left positive, congrArg (fun t => k * t)⟩
private theorem natScaleEqRight {a b k : Nat} (positive : 0 < k) :
    a * k = b * k ↔ a = b :=
  ⟨Nat.mul_right_cancel positive, congrArg (fun t => t * k)⟩

-- First normalize the Boolean and ring syntax without expanding products.
-- Discharge multiplier side conditions from the public domain only.
macro "row_simplify" : tactic => `(tactic|
  ((try simp (disch := omega) only [intScaleLe, natScaleLe, intScaleLeRight, natScaleLeRight,
    intScaleLt, intScaleLtRight, natScaleEq, natScaleEqRight, Nat.mul_lt_mul_right,
    Int.mul_eq_mul_left_iff, Int.mul_eq_mul_right_iff, Nat.mul_lt_mul_left] at *) <;>
   (try simp only [and_assoc, and_left_comm, and_comm, or_assoc, or_left_comm,
     or_comm, eq_comm, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
     Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Int.add_assoc,
     Int.add_left_comm, Int.add_comm, Int.mul_assoc, Int.mul_left_comm,
     Int.mul_comm] at *)))
end RowAuto

def submitted : RowCheck.Verdict Standard.domain Standard.row Candidate.row := by
  first
  | apply RowCheck.Verdict.equivalent
    intro x _hx
    first
    | exact Iff.rfl
    | solve | simp [Candidate.row, Standard.row, Nat.add_comm, Int.add_comm,
                    Nat.mul_comm, Int.mul_comm]
    | unfold Candidate.row Standard.row
      unfold Standard.domain at _hx
      first
      | omega
      | solve | row_simplify <;> omega
      | solve
        | simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
                     Nat.mul_add, Nat.add_mul] at * <;> row_simplify <;> omega
  | exact .different ⟨Standard.pass, Standard.accepts_example.1, by
      unfold Standard.row Candidate.row Standard.pass
      decide⟩
  | exact .different ⟨Standard.fail, Standard.rejects_example.1, by
      unfold Standard.row Candidate.row Standard.fail
      decide⟩
  | exact .unknown
"""


def coordinate_sorts(contract):
    """Recognize the public flat record; any other shape simply skips enumeration."""
    block = re.search(r"(?m)^structure Input where\s*\n([\s\S]*?)^\s*deriving\s+Repr\b", contract)
    if not block:
        return []
    fields = []
    for raw in block.group(1).splitlines():
        line = raw.partition("--")[0].strip()
        if not line:
            continue
        field = re.fullmatch(r"[A-Za-z_]\w*\s*:\s*(Int|Nat)", line)
        if not field:
            return []
        fields.append(field[1])
    return fields


MAX_POINTS = 192
MAX_LITERAL_DIGITS = 12
MAX_LITERAL_HINTS = 12
LITERAL = re.compile(rf"(?<![\w.])-?[0-9](?:_?[0-9]){{0,{MAX_LITERAL_DIGITS - 1}}}(?![\w.])")
TOKENS = re.compile(r"\w+|[^\s]")
NUMBER = re.compile(rf"[0-9](?:_?[0-9]){{0,{MAX_LITERAL_DIGITS - 1}}}")
OPERATORS = {"+": (1, operator.add), "-": (1, operator.sub), "*": (2, operator.mul)}
MAX_HINT_VALUE = 10**MAX_LITERAL_DIGITS - 1


def arithmetic_hints(source):
    """Read bounded integer subexpressions as search hints, without executing Lean or Python code."""
    tokens = [m[0] for m in islice(TOKENS.finditer(source[:65536]), 4096)]

    def parse(pos, limit, minimum=0, depth=0):
        if pos >= limit or depth > 8:
            raise ValueError
        token = tokens[pos]
        pos += 1
        if NUMBER.fullmatch(token):
            value = int(token.replace("_", ""))
        elif token == "(":
            value, pos = parse(pos, limit, depth=depth + 1)
            if pos >= limit or tokens[pos] != ")":
                raise ValueError
            pos += 1
        elif token == "-":
            value, pos = parse(pos, limit, 3, depth + 1)
            value = -value
        else:
            raise ValueError
        while pos < limit and tokens[pos] in OPERATORS:
            priority, operation = OPERATORS[tokens[pos]]
            if priority < minimum:
                break
            try:
                right, end = parse(pos + 1, limit, priority + 1, depth + 1)
            except ValueError:
                break
            result = operation(value, right)
            if abs(result) > MAX_HINT_VALUE:
                break
            value, pos = result, end
        return value, pos

    for start, token in enumerate(tokens):
        if token not in {"-", "("} and not NUMBER.fullmatch(token):
            continue
        try:
            value, end = parse(start, min(start + 32, len(tokens)))
        except ValueError:
            continue
        if end - start >= 3:
            yield value


def integer_points(sorts, candidate, budget=MAX_POINTS):
    """Bounded deterministic small grid plus sparse points at candidate constants."""
    budget = min(budget, MAX_POINTS)
    if not sorts or len(sorts) > 32 or budget <= 0:
        return []
    small = [0, 1, -1, 2, -2]
    hints = {}
    literal_values = (int(m[0].replace("_", "")) for m in LITERAL.finditer(candidate[:65536]))
    for value in chain(arithmetic_hints(candidate), literal_values):
        if value not in small:
            hints[value] = None
        if len(hints) == MAX_LITERAL_HINTS:
            break
    values = [0, *hints, *small[1:]]
    n = len(sorts)
    points = {}

    def add(point):
        if all(v >= 0 or t == "Int" for v, t in zip(point, sorts)):
            points[tuple(point)] = None
        return len(points) >= budget

    for v in values:
        if add([v] * n):
            return list(points)
    # One and two equal coordinates pick up gates, matching capacities and thresholds.
    for v in values[1:]:
        for k in (1, 2):
            for group in combinations(range(n), k):
                if add([v if i in group else 0 for i in range(n)]):
                    return list(points)
    # Complete small Boolean cube first; then lexicographically enumerate the signed grid.
    for alphabet in ([0, 1], [0, 1, -1, 2, -2]):
        axes = [[v for v in alphabet if v >= 0 or t == "Int"] for t in sorts]
        for point in product(*axes):
            if add(point):
                return list(points)
    return list(points)


def search_source(sorts, points):
    # The executable search returns an index. Its output is never proof evidence.
    data = ";".join(",".join(map(str, point)) for point in points)
    fields = [f"(a[{index}]!).toNat" if t == "Nat" else f"a[{index}]!"
              for index, t in enumerate(sorts)]
    return f'''import Standard
import Candidate
private def decode (s : String) : Contract.Input :=
  let a : Array Int := ((s.splitOn ",").map (fun x => x.toInt?.getD 0)).toArray
  ⟨{", ".join(fields)}⟩
private def disagree (s : String) : Bool :=
  let x := decode s
  @decide (Standard.domain x ∧ ¬ (Standard.row x ↔ Candidate.row x)) (by
    unfold Standard.domain Standard.row Candidate.row
    infer_instance)
private def found : Option (Nat × String) :=
  ("{data}".splitOn ";").enum.find? (fun item => disagree item.2)
#eval IO.println ("ROWPROBE " ++ toString ((found.map Prod.fst).getD {len(points)}))
'''


def refine_unknown(lean, work, header, probes, output, run_lean, timeout):
    """Propose a new point only after the ordinary search returned unknown; prove it concretely."""
    if AUTO not in header or not re.search(r"(?m)^RESULT unknown\s*$", output):
        return header, output
    sorts = coordinate_sorts((work / "Contract.lean").read_text(encoding="utf8"))
    points = integer_points(sorts, (work / "Candidate.lean").read_text(encoding="utf8"))
    if not points:
        return header, output
    try:
        search_log = run_lean(lean, work, ["--stdin"], search_source(sorts, points), min(timeout, 5))
    except (ValueError, TimeoutExpired):
        # Noncomputable candidate predicates and budget exhaustion give no new certificate.
        return header, output
    hits = re.findall(r"(?m)^ROWPROBE ([0-9]+)\s*$", search_log)
    if len(hits) != 1 or len(hits[0]) > len(str(len(points))) or int(hits[0]) >= len(points):
        return header, output
    coords = ", ".join(str(v) for v in points[int(hits[0])])
    proof = f'''def submitted : RowCheck.Verdict Standard.domain Standard.row Candidate.row := by
  exact .different ⟨⟨{coords}⟩, by unfold Standard.domain; decide,
                    by unfold Standard.row Candidate.row; decide⟩
'''
    certified_header = header.replace(AUTO, proof, 1)
    try:
        certified_log = run_lean(lean, work, ["--stdin"], certified_header + probes, timeout)
    except (ValueError, TimeoutExpired):
        return header, output
    return certified_header, certified_log
