"""Prove projected precedence encodings with a horizon-dependent big M.

A precedence bit orders the two starts and ends on parallel movements.
Opposing movements only need a cross gap. Disabling an unselected pair
is valid after proving the horizon bounds on both sides, including fixed
movements from the input. The reverse implication also checks that the
order predicate is symmetric, so testing just one index order suffices.
"""
import re

from whole.solver_transfer import helpers


IMPORTS = ("Mathlib.Data.Real.Basic", "Mathlib.Algebra.BigOperators.Fin",
           "Mathlib.Tactic.Linarith", "Mathlib.Tactic.NormNum")


def _roles(reference):
    name = r"([A-Za-z][A-Za-z0-9_]*)"
    direction = re.search(r"if \w+\." + name + r" = \w+\.\1 then\s*\(", reference)
    timing = re.search(r"x\." + name + r"\s+\w+\s+\w+\s+\w+\s*≤\s*([1-9]\d{0,5})\s*\*", reference)
    switch = re.search(r"if x\." + name + r"\s+\w+\s+\w+ then 1 else 0", reference)
    fixed = re.search(r"\(d\." + name + r"\s+\w+\s+\w+\s+\w+\)\s+\(d\." + name + r"\s+\w+\s+\w+\)", reference)
    if not (direction and timing and switch and fixed):
        return None
    gaps = re.findall(r"\+\s*d\." + name + r"\s*≤", reference[direction.end():])[:6]
    if len(gaps) != 6 or gaps[:2] != gaps[2:4] or gaps[4] != gaps[5]:
        return None
    return dict(dir=direction[1], s=timing[1], H=timing[2], pick=switch[1], item=fixed[1],
                fixed=fixed[2], a=gaps[0], b=gaps[1], c=gaps[4])


def applicable(reference, compiled):
    rows = compiled.get("feasible", "")
    return "∃" in rows and "Bool" in rows and "max" in rows and _roles(reference) is not None


def source(reference, compiled):
    fields = _roles(reference)
    if not fields:
        raise ValueError("missing horizon or gap structure")
    fields["defs"] = ", ".join(("gold", "submitted", "WholeReference.model", *helpers(reference)))
    body = _KERNEL + _TRANSFER.replace("@pairBound@", _PAIR).replace("@fixedBound@", _FIXED)
    for key, field in fields.items():
        body = body.replace("@" + key + "@", field)
    return body


_KERNEL = """namespace GapTransfer
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

def safe (d : Prop) [Decidable d] (s e u v a b c : ℕ) : Prop :=
  if d then
    (s+a ≤ u ∧ e+b ≤ v) ∨ (u+a ≤ s ∧ v+b ≤ e)
  else e+c ≤ u ∨ v+c ≤ s

theorem swap {d d' : Prop} [Decidable d] [Decidable d'] (s e u v a b c : ℕ)
    (h : d ↔ d') : safe d s e u v a b c → safe d' u v s e a b c := by
  by_cases hd : d
  · simp only [safe, if_pos hd, if_pos (h.mp hd)]
    exact Or.symm
  · simp only [safe, if_neg hd, if_neg (h.not.mp hd)]
    exact Or.symm

def encode (d : Prop) [Decidable d] (s e u v a b c : ℕ) (M shift : ℝ) : Prop :=
  ∃ z : Bool,
    let p : ℝ := if z then 1 else 0
    let f := M * (1-p)
    let g := M * p
    if d then
      ((u:ℝ)-s ≥ ((a:ℝ)-f)-shift ∧ (v:ℝ)-e ≥ ((b:ℝ)-f)-shift ∧
       (s:ℝ)-u ≥ ((a:ℝ)-g)-shift ∧ (e:ℝ)-v ≥ ((b:ℝ)-g)-shift)
    else
      ((u:ℝ)-e ≥ ((c:ℝ)-f)-shift ∧ (s:ℝ)-v ≥ ((c:ℝ)-g)-shift)

private theorem exactGap (x y g : ℕ) :
    ((y:ℝ)-x ≥ (g:ℝ)) ↔ x + g ≤ y := by
  rw [ge_iff_le, le_sub_iff_add_le, add_comm, ← Nat.cast_add, Nat.cast_le]

private theorem slackGap {M : ℝ} {x g : ℕ} (y : ℕ) (h : (x:ℝ)+g ≤ M) :
    ((y:ℝ)-x ≥ (g:ℝ)-M) := by
  linarith only [h, Nat.cast_nonneg (α := ℝ) y]

private theorem shiftGap {x y g : ℕ} {M δ θ : ℝ}
    (h : (y:ℝ)-x ≥ (g:ℝ)-M) (hθ : 0 ≤ θ) (hδ : M ≤ δ) :
    (y:ℝ)-x ≥ ((g:ℝ)-θ)-δ := by linarith only [h, hθ, hδ]

def bit (z : Bool) : ℝ := if z then 1 else 0

theorem project (d : Prop) [Decidable d] (s e u v a b c : ℕ)
    (M : ℝ) (A B : Bool)
    (sa : (s:ℝ)+a ≤ M) (ua : (u:ℝ)+a ≤ M)
    (eb : (e:ℝ)+b ≤ M) (vb : (v:ℝ)+b ≤ M)
    (ec : (e:ℝ)+c ≤ M) (vc : (v:ℝ)+c ≤ M) :
    encode d s e u v a b c M (M * (2 - bit A - bit B)) ↔
    (A = true → B = true → safe d s e u v a b c) := by
  have hM : 0 ≤ M := le_trans (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) sa
  have h₁ := slackGap u sa
  have h₂ := slackGap v eb
  have h₃ := slackGap s ua
  have h₄ := slackGap e vb
  have h₅ := slackGap u ec
  have h₆ := slackGap s vc
  by_cases enabled : A = true ∧ B = true
  · rcases enabled with ⟨rfl,rfl⟩
    have off : (2:ℝ) - 1 - 1 = 0 := by norm_num
    by_cases hd : d <;>
      simp only [encode, bit, safe, Bool.exists_bool, off, hd, Bool.false_eq_true, if_false,
        if_true, sub_self, sub_zero, mul_zero, mul_one, h₁, h₂, h₃, h₄, h₅, h₆, exactGap, true_implies,
        true_and, and_true, or_comm]
  · have relaxed : M ≤ M * (2 - bit A - bit B) := by
      cases A <;> cases B <;> norm_num [bit] at enabled ⊢ <;> linarith
    refine ⟨fun _ ha hb => (enabled ⟨ha,hb⟩).elim, fun _ => ?_⟩
    refine ⟨true, ?_⟩
    simp only [if_true, sub_self, mul_zero, mul_one]
    split
    · exact ⟨shiftGap h₁ le_rfl relaxed, shiftGap h₂ le_rfl relaxed,
        shiftGap h₃ hM relaxed, shiftGap h₄ hM relaxed⟩
    · exact ⟨shiftGap h₅ le_rfl relaxed, shiftGap h₆ hM relaxed⟩

theorem bound (d : Prop) [Decidable d] (s e u v a b c : ℕ) (A B : Bool)
    (hs : s ≤ @H@) (he : e ≤ @H@) (hu : u ≤ @H@) (hv : v ≤ @H@) :
    let M := (@H@:ℝ) + max (a:ℝ) (max (b:ℝ) (c:ℝ))
    encode d s e u v a b c M (M * (2 - bit A - bit B)) ↔
      (A = true → B = true → safe d s e u v a b c) := by
  have ha := le_max_left (a:ℝ) (max (b:ℝ) (c:ℝ))
  have hb := (le_max_left (b:ℝ) (c:ℝ)).trans (le_max_right (a:ℝ) _)
  have hc := (le_max_right (b:ℝ) (c:ℝ)).trans (le_max_right (a:ℝ) _)
  dsimp only
  apply project
  all_goals
    apply add_le_add
    · exact_mod_cast (by assumption)
    · assumption

end GapTransfer
"""

_PAIR = """GapTransfer.bound
          ((d.@item@ j r e).@dir@ = (d.@item@ k q f).@dir@)
          _ _ _ _ d.@a@ d.@b@ d.@c@ (x.@pick@ j r) (x.@pick@ k q)
          (high j r e) (finish j r e) (high k q f) (finish k q f)"""

_FIXED = """GapTransfer.bound
          ((d.@item@ j r e).@dir@ = (d.@fixed@ t i).@dir@)
          _ _ _ _ d.@a@ d.@b@ d.@c@ (x.@pick@ j r) true
          (high j r e) (finish j r e) ((hd.1 t i).1.trans (hd.1 t i).2) (hd.1 t i).2"""

_TRANSFER = """open GapTransfer
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 1600000 =>
    apply Pilot.Finding.equivalent
    intro p
    apply PlanGraph.equivalentOfTransfers
    · rfl
    all_goals
      intro d hd x hx
      refine ⟨x, ?_, rfl, rfl⟩
      dsimp only [@defs@] at hd hx ⊢
    · rcases hx with ⟨one, rows, pairs, fixed⟩
      have start := fun j r e => ((rows j r).1 e).1
      have finish := fun j r e => ((rows j r).1 e).2.1
      have high : ∀ j r e, x.@s@ j r e ≤ @H@ := by
        intro j r e
        have h := start j r e
        cases z : x.@pick@ j r <;> simp [z] at h <;> omega
      refine ⟨one, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j r e
        exact ⟨high j r e, finish j r e, start j r e, ((rows j r).1 e).2.2⟩
      · intro j r e he
        have h0 : e = 0 := Fin.ext he
        subst e
        simp only [Nat.zero_max]
        exact ⟨(rows j r).2.1, (rows j r).2.2.1⟩
      · intro j r e he
        have h0 : e = 0 := Fin.ext he
        subst e
        have h := (rows j r).2.2.2
        simp only [Nat.cast_mul, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, neg_sub] at h
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      · intro j r i
        have w := (rows j r).2.2.2.2.2.2.2 i
        refine ⟨?_, w⟩
        have hw := high j r i.succ
        rw [w.2.2] at hw
        exact (Nat.le_add_left _ _).trans hw
      · intro j r e k q f h
        apply (@pairBound@).mpr
        intro hj hk
        exact pairs j k (by exact Fin.ne_of_val_ne (Nat.ne_of_lt h.1)) r q hj hk e f h.2
      · intro j r e t i h
        apply (@fixedBound@).mpr
        intro hj _
        exact fixed j r hj e t i h
    · rcases hx with ⟨one, bounds, dep, cost, stay, pairs, fixed⟩
      have high := fun j r e => (bounds j r e).1
      have finish := fun j r e => (bounds j r e).2.1
      refine ⟨one, ?_, ?_, ?_⟩
      · intro j r
        have ht := dep j r 0 rfl
        have hc := cost j r 0 rfl
        simp only [Nat.zero_max] at ht
        simp only [Nat.cast_mul, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, neg_sub]
        refine ⟨?_, ht.1, ht.2, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, fun i => (stay j r i).2⟩
        intro e
        exact ⟨(bounds j r e).2.2.1, finish j r e, (bounds j r e).2.2.2⟩
      · have ordered := by
          exact fun j r e k q f lt eq h g =>
            (@pairBound@).mp (pairs j r e k q f ⟨lt,eq⟩) h g
        intro j k ne r q hj hk e f eq
        rcases lt_or_gt_of_ne ne with lt|gt
        · exact ordered j r e k q f lt eq hj hk
        · exact swap _ _ _ _ _ _ _ eq_comm (ordered k q f j r e gt eq.symm hk hj)
      · intro j r hj e t i h
        exact (@fixedBound@).mp (fixed j r e t i h) hj rfl
  | exact .unknown
end
#print axioms finding
#reduce finding.status
"""
