import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PlanGraph
import GraphTransfer
import Submission
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option maxRecDepth 6400
def gold (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) := WholeReference.model p
open WholeReference
open scoped BigOperators
namespace OrtopiaOpen
open Lean Meta Elab Tactic
private def expandSelected (target : Expr) (ids : List String) : MetaM Expr :=
  Meta.transform target (pre := fun e => do
    if let .const c _ := e.getAppFn then
      if let some user := privateToUserName? c then
        if ids.contains user.toString then
          if let some v ← unfoldDefinition? e then return .visit v
    return .continue)
elab "ortopia_open " id:ident " [" ns:ident,* "]" : tactic => withMainContext do
  let names := ns.getElems.toList.map fun i =>
    if i.getId.isAtomic then "WholeReference." ++ i.getId.toString else i.getId.toString
  let localId ← getFVarId id
  let typ ← inferType (mkFVar localId)
  let g ← (← getMainGoal).changeLocalDecl localId (← expandSelected typ names)
  let g ← g.withContext do g.change (← expandSelected (← g.getType) names)
  replaceMainGoal [g]
end OrtopiaOpen



/- Decompose a proof into usable facts. Reassemble the target as a proof term,
   without rewriting the whole model by associativity and commutativity. -/
theorem fullClaim : (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  intro p
  have minimum {α : Type} [Fintype α] (c : α → ℝ) (a : α) :
      Classical.epsilon (fun v => (∃ i, c i = v) ∧ ∀ i, v ≤ c i) = sInf (Set.range c) := by
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ c ⟨a,Finset.mem_univ _⟩
    have hm := Classical.epsilon_spec (p:=fun v => (∃ i, c i = v) ∧ ∀ i, v ≤ c i)
      ⟨c i,⟨i,rfl⟩,fun j => hi j (Finset.mem_univ _)⟩
    symm
    apply IsLeast.csInf_eq
    exact ⟨hm.1,by rintro _ ⟨k,rfl⟩; exact hm.2 k⟩
  have rounded (r : ℝ) : Classical.epsilon (fun z : ℤ => (z:ℝ)-1 < r ∧ r ≤ z) = ⌈r⌉ := by
    have hz := Classical.epsilon_spec (p:=fun z : ℤ => (z:ℝ)-1 < r ∧ r ≤ z)
      ⟨⌈r⌉, Int.ceil_lt_add_one r |> (sub_lt_iff_lt_add.mpr),Int.le_ceil r⟩
    exact (Int.ceil_eq_iff.mpr hz).symm
  have valueTransfer (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p)
      (hx : (gold p).feasible d x) : (gold p).value d x = (submitted p).value d x := by
    have i : Fin p.stations := ⟨0,hd.1⟩
    have a : WholeReference.Arc p := ⟨(0,i.succ),Fin.ne_of_val_ne (by simp)⟩
    simp only [div_one, mul_one, one_mul, add_zero, zero_add, sub_zero, zero_mul, mul_zero, zero_div, ge_iff_le, gt_iff_lt, not_lt, not_le, neg_neg, not_not, Nat.cast_zero, Nat.cast_one, and_true, true_and, false_or, or_false, and_self, or_self, ite_true, ite_false, gold,WholeReference.model,submitted]
    ortopia_open hx [minCost,bit]
    rw [minimum d.distanceCost a]
  have injection : Function.Injective (fun i : J p => i.succ) := fun _ _ h => Fin.succ_inj.mp h
  have card (v : Finset (J p)) : (v.image Fin.succ).card = v.card := Finset.card_image_of_injective _ injection
  have cover (v : Finset (N p)) (hz : 0 ∉ v) :
      ∃ w : Finset (J p), w.image Fin.succ = v := by
    let u := Finset.univ.filter fun i : J p => i.succ ∈ v
    refine ⟨u,?_⟩
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hz,Fin.succ_ne_zero]
    · simp [u]
  have both : ∀ d : GInput p, (gold p).accepts d → ∀ x : GPlan p,
      (gold p).feasible d x ↔ (submitted p).feasible d x := by
    intro d hd x
    have same (j : J p) : ((sInf {n : Nat | d.tolerance * d.docks j ≤ n} : Nat) : ℝ) =
        (⌈d.tolerance * d.docks j⌉ : ℤ) := by
      let r := d.tolerance * (d.docks j : ℝ)
      have pos : 0 ≤ r := mul_nonneg hd.2.2.2.1 (Nat.cast_nonneg _)
      have s : IsLeast {n : Nat | r ≤ n} ⌈r⌉₊ :=
        ⟨Nat.le_ceil r,fun n h => Nat.ceil_le.mpr (show r ≤ (n:ℝ) from h)⟩
      rw [s.csInf_eq]
      have e : (⌈r⌉₊ : ℤ) = ⌈r⌉ := by
        symm
        apply Int.ceil_eq_iff.mpr
        push_cast
        exact ⟨sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one pos), Nat.le_ceil _⟩
      change ((⌈r⌉₊ : Nat):ℝ) = (⌈r⌉ : ℤ)
      rw [← e]
      simp
    dsimp only [gold,WholeReference.model,submitted]
    ortopia_open hd [bit,ceilInteger,arcSum]
    simp only [rounded,same]
    constructor
    · rintro ⟨deg,large,two,cap,load⟩
      refine ⟨fun a => by cases x.selected a <;> simp,deg,?_,?_,cap,?_,?_,?_⟩
      · intro v hv
        have zero : (0 : N p) ∉ v.image Fin.succ := by simp [Fin.succ_ne_zero]
        rcases lt_or_eq_of_le hv with h | h
        · simpa only [card] using large (v.image Fin.succ) zero (by rw [card]; exact h)
        · obtain ⟨i,j,diff,eq⟩ := Finset.card_eq_two.mp h.symm
          let a : Arc p := ⟨(i.succ,j.succ),mt Fin.succ_inj.mp diff⟩
          let b : Arc p := ⟨(j.succ,i.succ),Ne.symm a.property⟩
          have ne : a ≠ b := fun g => a.property (congrArg (fun z : Arc p => z.val.1) g)
          have ok := two a (Fin.succ_ne_zero i) (Fin.succ_ne_zero j)
          change (if x.selected a then (1:ℝ) else 0) + (if x.selected b then (1:ℝ) else 0) ≤ 1 at ok
          have pair (c : Arc p) : (c.val.1 ∈ v.image Fin.succ ∧ c.val.2 ∈ v.image Fin.succ) ↔ c ∈ ({a,b} : Finset (Arc p)) := by
            rcases c with ⟨⟨z,w⟩,n⟩
            change z ≠ w at n
            simp [eq,a,b,Subtype.ext_iff]
            constructor
            · rintro ⟨h1,h2⟩
              rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> subst z <;> subst w <;> simp_all only [ne_eq,not_true_eq_false, and_self,true_or, or_true]
            · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
          simp only [pair,h.symm]
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,Finset.univ_inter]
          have ab : a ∉ ({b}:Finset (Arc p)) := by simpa using ne
          rw [Finset.sum_insert ab,Finset.sum_singleton]
          norm_num only [Nat.cast_ofNat, show (2:ℝ)-1=1 by norm_num]
          exact ok
      · intro a b h
        obtain ⟨l,r,h₁,h₂⟩ := h
        have e : b = ⟨(a.val.2,a.val.1),Ne.symm a.property⟩ := Subtype.ext (Prod.ext h₁ h₂)
        subst b
        exact two a (fun g => l (congrArg Fin.val g)) (fun g => r (congrArg Fin.val g))
      · intro s j
        apply Eq.trans _ (load s j).1
        congr 1 <;> apply Finset.sum_congr rfl <;> intro a ha <;> split <;> rename_i h <;> simp only [h,ite_false,ite_true]
      · intro s j
        rw [min_comm]
        exact ⟨(load s j).2.1,(load s j).2.2.1⟩
      · intro s j
        rw [min_comm]
        exact (load s j).2.2.2
    · rintro ⟨_,deg,cut,two,cap,bal,hi,lo⟩
      refine ⟨deg,?_,?_,cap,?_⟩
      · intro v hz hv
        obtain ⟨w,rfl⟩ := cover v hz
        rw [card] at hv ⊢
        exact cut w (le_of_lt hv)
      · intro a l r
        exact two a ⟨(a.val.2,a.val.1),Ne.symm a.property⟩
          ⟨fun h => l (Fin.ext h),fun h => r (Fin.ext h),rfl,rfl⟩
      · intro s j
        have h := hi s j
        have g := lo s j
        rw [min_comm] at h g
        refine ⟨Eq.trans ?_ (bal s j),h.1,h.2,g⟩
        congr 1 <;> apply Finset.sum_congr rfl <;> intro a ha <;> split <;> rename_i cond <;> simp only [cond,ite_false,ite_true]
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · exact fun d hd x hx => ⟨x,(both _ hd x).mp hx,rfl,(valueTransfer _ hd x hx).symm⟩
  · intro d hd x hx
    have h := (both _ hd x).mpr hx
    exact ⟨x,h,rfl,valueTransfer _ hd x h⟩
end
#print axioms fullClaim


#check fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check fullClaim
