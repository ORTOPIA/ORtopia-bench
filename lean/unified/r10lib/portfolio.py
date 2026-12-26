"""Higher-order matching, normalization and bounded transfer alternatives."""

from pathlib import Path
import re
from .routes import branches


def deep():
    return (Path(__file__).with_name("MatchRows.lean")).read_text(encoding="utf8")


def rewrite(k, nm, src, mode):
    if "Positive" not in nm:
        return src
    s = src
    if "ortopia_from" in s:
        s = s.replace("theorem fullClaim", deep() + "\ntheorem fullClaim")
        s = s.replace("ortopia_from", "match_rows")
    norms = "div_one, mul_one, one_mul, add_zero, zero_add, sub_zero, zero_mul, mul_zero, zero_div, ge_iff_le, gt_iff_lt, not_lt, not_le, neg_neg, not_not, Nat.cast_zero, Nat.cast_one, and_true, true_and, false_or, or_false, and_self, or_self, ite_true, ite_false"
    s = re.sub(r"simp only \[(?=gold\b|submitted\b)", "simp only [" + norms + ", ", s)
    if mode == "wide":
        s = s.replace(
            "try simp only [ge_iff_le",
            "try simp only [div_one, Nat.cast_add, add_zero, mul_one, zero_add, one_mul, pow_two, Finset.sum_filter, ge_iff_le",
        )
        s = s.replace("Nat.cast_one] <;> rfl", "Nat.cast_one, div_one] <;> first | rfl | ring")
    if mode == "broad":
        s = s.replace(
            "theorem fullClaim",
            """theorem bitAlternative (z : Bool) : z = true ∨ z = false := by cases z <;> simp
theorem bitZero (z : Bool) : ((if z = true then (1 : ℝ) else 0) = 0) ↔ z = false := by cases z <;> simp
theorem bitOne (z : Bool) : ((if z = true then (1 : ℝ) else 0) = 1) ↔ z = true := by cases z <;> simp
theorem fullClaim""",
        )
        s = s.replace(
            "try simp only [ge_iff_le",
            "try simp only [bitAlternative, bitZero,bitOne,div_one, Nat.cast_add, add_zero, mul_one, zero_add, one_mul, pow_two, Finset.sum_filter, forall_const, true_and, and_true,ge_iff_le",
        )
        s = s.replace("sub_eq_add_neg,add_assoc,mul_assoc", "sub_eq_add_neg,add_assoc,mul_assoc")

        s = re.sub(
            r"(?m)^([ ]*)\| match_rows hx$",
            r"\1| match_rows hx\n\1| (simp only [forall_and,and_imp,and_assoc,ge_iff_le,gt_iff_lt,forall_const,not_not,Finset.sum_filter,pow_two,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,sub_eq_add_neg,add_assoc,mul_assoc] at hx ⊢ <;> match_rows hx)",
            s,
        )
    return s


def variants(k, prefix, gold, task):
    if task in ("wide", "broad", "cross"):
        for nm, src in branches(k, prefix, gold):
            if "Negative" in nm:
                continue
            if task in ("broad", "cross") and nm.endswith("2") and "Positive" in nm:
                continue
            candidate = rewrite(k, nm, src, "broad" if task == "cross" else task)
            if task == "cross":
                candidate = candidate.replace(
                    "            | (intros; first | ring | linarith | omega)",
                    "            | (intros; first | ring | omega)",
                )
                candidate = candidate.replace(
                    "            | ortopia_from facts", "            | match_rows facts"
                )
                candidate = candidate.replace(
                    "          skip",
                    "          try simp only [bitAlternative,bitZero,bitOne,true_and,and_true,forall_const,forall_and,and_imp,ite_true,ite_false,decide_eq_true_eq, not_not] at hx ⊢",
                )
                candidate = candidate.replace("try simp only [Finset.sum_comm,", "try simp only [")
                candidate = candidate.replace(
                    "Finset.sum_comm, Finset.sum_add_distrib", "Finset.sum_add_distrib"
                )
                candidate = candidate.replace(
                    " <;> assumption", " <;> first | assumption | match_rows hx"
                )
            yield nm, candidate
