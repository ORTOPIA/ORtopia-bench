"""Recover complete and truncated minimum on/off intervals.

On a finite mask of size k, terms in [0, 1] have sum at least k iff
each selected term equals one. Prove the mask counts by induction.
For the affine dispatch, justify each dependent time cast before
rewriting the predecessor and shifting between nodal and line flows.
"""


IMPORTS = ("Mathlib.Algebra.BigOperators.Fin", "Mathlib.Algebra.Order.BigOperators.Group.Finset",
           "Mathlib.Tactic.NormNum", "Mathlib.Tactic.Linarith")


def applicable(reference, compiled):
    return (compiled.get("observe") == "x"
            and all(t in reference for t in ("def dispatch ", "def prior ", "def commitmentOk ",
                                            "def flow ", "def feasible ", "def bit ", "d.vertex"))
            and all(t in compiled.get("feasible", "") for t in (
                ".upTime", ".downTime", ".coefficient", ".shiftFactor", ".downRamp", ".initialCommit")))


def source(reference, compiled):
    return _SOURCE


MASK_LEMMAS = """private theorem prefixCard {n : Nat} (k : Nat) (h : k ≤ n) :
    (∑ j : Fin n, if j.val < k then (1:ℝ) else 0) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have singleton : (∑ j : Fin n, if j.val = k then (1:ℝ) else 0) = 1 := by
      have e : ∀ j : Fin n, j.val = k ↔ j = ⟨k,h⟩ := fun _ => ⟨fun a => Fin.ext a,fun a => congrArg Fin.val a⟩
      simp [e]
    conv_rhs => rw [Nat.cast_succ,← singleton,← ih (by omega),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> first | omega | norm_num

private theorem card {n : Nat} (t : Fin n) (k : Nat) (h : t.val+k ≤ n) :
    (∑ j : Fin n, if t.val ≤ j.val ∧ j.val < t.val+k then (1:ℝ) else 0) = k := by
  have e : (∑ j : Fin n, if j.val < t.val+k then (1:ℝ) else 0) -
      (∑ j : Fin n, if j.val < t.val then (1:ℝ) else 0) = k := by
    rw [prefixCard _ h,prefixCard _ t.isLt.le,Nat.cast_add]
    exact add_sub_cancel_left _ _
  rw [← e,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> first | omega | norm_num

private theorem full {n : Nat} (P : Fin n → Prop) [DecidablePred P]
    (f : Fin n → ℝ) (k : Nat) (b : Bool) (bd : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    (cnt : (∑ j : Fin n, if P j then (1:ℝ) else 0) = k) :
    ((∑ j : Fin n, if P j then f j else 0) ≥ (k:ℝ)*bit b) ↔
      ∀ j, P j → b = true → f j = 1 := by
  cases b
  · simp only [bit,Bool.false_eq_true,ite_false,mul_zero,ge_iff_le]
    exact iff_of_true (Finset.sum_nonneg fun j _ => by split; exact (bd j).1; exact le_rfl)
      (fun _ _ h => by contradiction)
  · simp only [bit,ite_true,mul_one,ge_iff_le,forall_const]
    let x := fun j => if P j then f j else 0
    let y := fun j => if P j then (1:ℝ) else 0
    have e : ∀ j ∈ Finset.univ, x j ≤ y j := by
      intro j _
      by_cases h : P j <;> simp [x,y,h,bd]
    rw [← cnt]
    constructor
    · intro g j hj
      have same := (Finset.sum_eq_sum_iff_of_le e).mp (le_antisymm (Finset.sum_le_sum e) g)
      simpa [x,y,hj] using same j (Finset.mem_univ _)
    · intro g
      exact le_of_eq (Finset.sum_congr rfl fun j _ => by by_cases h : P j <;> simp [h,g])

"""


_SOURCE = """open WholeReference
namespace TimeMask

""" + MASK_LEMMAS + """private theorem window {n : Nat} (t : Fin n) (k : Nat) (f : Fin n → ℝ) (b : Bool)
    (bd : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    (∀ j : Fin n, t ≤ j → j.val < t.val+k → b = true → f j = 1) ↔
      (t.val+k ≤ n → (∑ j, if t.val ≤ j.val ∧ j.val < t.val+k then f j else 0) ≥ (k:ℝ)*bit b) ∧
      (n ≤ t.val+k → (∑ j, if t.val ≤ j.val then f j else 0) ≥ ((n-t.val:Nat):ℝ)*bit b) := by
  have last : (∑ j : Fin n, if t.val ≤ j.val then (1:ℝ) else 0) = ((n-t.val:Nat):ℝ) := by
    have aux := card t (n-t.val) (by omega)
    simpa only [Nat.add_sub_of_le t.isLt.le,Fin.isLt,and_true] using aux
  constructor
  · intro g
    exact ⟨fun h => (full _ _ _ _ bd (card t k h)).mpr (fun j e => g j e.1 e.2),
      fun h => (full _ _ _ _ bd last).mpr (fun j e => g j e (by omega))⟩
  · rintro ⟨a,c⟩ j h e
    rcases le_total (t.val+k) n with q|q
    · exact (full _ _ _ _ bd (card t k q)).mp (a q) j ⟨h,e⟩
    · exact (full _ _ _ _ bd last).mp (c q) j h

private theorem bitOn (b : Bool) : bit b = 1 ↔ b = true := by cases b <;> norm_num [bit]
private theorem bitOff (b : Bool) : 1-bit b = 1 ↔ b = false := by cases b <;> norm_num [bit]
private theorem priorCast {p : GParam} {α : Type} (x : Period p → α) (v : α) (t : Period p) :
    prior x v t = if t.val = 0 then v else x (↑(t.val-1) : Period p) := by
  have e : (↑(t.val-1) : Period p) = ⟨t.val-1,by omega⟩ :=
    Fin.ext ((Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega)))
  simp only [prior,e]
private theorem zeroPad {p : GParam} (r : Vertex p) (j : Fin p.demands)
    (d : GInput p) (t : Period p) (s : Fin (t.val+1)) :
    d.vertex r j ⟨s.val,by omega⟩ = d.vertex r j (↑s.val : Period p) := by
  congr 1
  exact Fin.ext ((Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))).symm

private theorem windows {n} (t : Fin n) (k : Nat) (g : Fin n → Bool) (b v : Bool) :
    (∀ j : Fin n, t ≤ j → j.val < t.val+k → b = true → g j = v) ↔
      let f := fun j => if v then bit (g j) else 1-bit (g j)
      (t.val+k ≤ n → (∑ j, if t.val ≤ j.val ∧ j.val < t.val+k then f j else 0) ≥ (k:ℝ)*bit b) ∧
      (n ≤ t.val+k → (∑ j, if t.val ≤ j.val then f j else 0) ≥ ((n-t.val:Nat):ℝ)*bit b) := by
  let f := fun j => if v then bit (g j) else 1-bit (g j)
  have h := window t k f b (by intro j; dsimp only [f]; cases v <;> cases g j <;> norm_num [bit])
  dsimp only [f] at h
  cases v <;> simpa only [ite_true,Bool.false_eq_true,ite_false,bitOn,bitOff] using h

private theorem reverseBound (u v a b : ℝ) :
    -a-b ≤ u-v ↔ v-u ≤ a+b := by constructor <;> intro h <;> linarith only [h]

private theorem genCost {p : GParam} (d : GInput p) (x : GPlan p) (r : Vertex p) :
    (∑ t, ∑ i, d.generationCost i * dispatch d x r i t) =
      ∑ i, ∑ t, d.generationCost i * dispatch d x r i t := Finset.sum_comm
end TimeMask
open TimeMask

def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 2600000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : GPlan p), (gold p).feasible d x ↔ (submitted p).feasible d x)
        (cost : ∀ d (x : GPlan p), (gold p).value d x = (submitted p).value d x) => ?_) ?rows ?cost
    case cost =>
      intro d x
      dsimp only [gold,WholeReference.model,submitted]
      exact congrArg (· + x.epigraph) (Finset.sum_comm)
    case rows =>
      intro d x
      dsimp only [gold,WholeReference.model,submitted,feasible,commitmentOk]
      simp only [genCost]
      simp only [windows,priorCast,apply_ite bit,ite_true,ite_false,Bool.false_eq_true,
        neg_mul,reverseBound,abs_le,flow,zero_sub,mul_sub,Finset.sum_sub_distrib,
        Finset.mul_sum,mul_assoc,dispatch,zeroPad]
      constructor
      · rintro ⟨h,c,g,l,e⟩
        exact ⟨fun i t => (h i t).1,fun i t => (h i t).2.1.1,fun i t => (h i t).2.1.2,
          fun i t => (h i t).2.2.1, fun i t => (h i t).2.2.2,
          fun r i t => ⟨(e r i t).1,(e r i t).2.1⟩,fun r i t => (e r i t).2.2.1,
          fun r i t => (e r i t).2.2.2,g,l,c⟩
      · rintro ⟨a,b,f,u,v,k,dn,up,g,l,c⟩
        exact ⟨fun i t => ⟨a i t,⟨b i t,f i t⟩,u i t,v i t⟩,c,g,l,
          fun r i t => ⟨(k r i t).1,(k r i t).2,dn r i t,up r i t⟩⟩
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d _ x h => ⟨x,(rows d x).mp h,rfl,(cost d x).symm⟩
    · exact fun d _ x h => ⟨x,(rows d x).mpr h,rfl,cost d x⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
"""
