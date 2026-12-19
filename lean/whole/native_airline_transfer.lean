import WholeReference
import NativeTransfer
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open WholeReference
open scoped BigOperators
namespace NativeAirline
noncomputable section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

abbrev Stock {p : Parameter} (d : Input p) := (i : Leg p) → Fin (d.capacity i+1)
theorem inventoriesComplete {p : Parameter} (d : Input p) {X : Type} [Fintype X]
    (x : X → Leg p → Nat) (bound : ∀ a i, x a i ≤ d.capacity i)
    (unique : ∀ a b, (∀ i, x a i=x b i) → a=b)
    (count : Fintype.card X = ∏ i, (d.capacity i+1)) :
    Function.Bijective (fun a i => (⟨x a i, Nat.lt_succ_of_le (bound a i)⟩ : Fin (d.capacity i+1))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b h; apply unique; intro i; exact congrArg Fin.val (congrFun h i)
  · simpa only [Fintype.card_pi,Fintype.card_fin] using count

theorem offersComplete {p : Parameter} {A : Type} [Fintype A]
    (flags : A → Product p → Bool)
    (unique : ∀ a b, (∀ j, flags a j=flags b j) → a=b)
    (count : Fintype.card A = ∏ _j : Product p, 2) :
    Function.Bijective (fun a => Finset.univ.filter (fun j => flags a j=true)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b h; apply unique; intro j
    change Finset.univ.filter (fun j => flags a j=true) = Finset.univ.filter (fun j => flags b j=true) at h
    have iff : flags a j=true ↔ flags b j=true := by
      simpa using (show j ∈ Finset.univ.filter (fun j => flags a j=true) ↔
        j ∈ Finset.univ.filter (fun j => flags b j=true) by rw [h])
    cases ha : flags a j <;> cases hb : flags b j <;> simp_all
  · simpa [Fintype.card_finset] using count

theorem nextIndex {n : Nat} (t u : Fin (n+1)) :
    (t.val < u.val ∧ ¬ ∃ v : Fin (n+1), t.val < v.val ∧ v.val < u.val) ↔ u.val=t.val+1 := by
  constructor
  · rintro ⟨lt,none⟩
    by_contra bad
    exact none ⟨⟨t.val+1,by omega⟩,by simp,by dsimp; omega⟩
  · intro h
    refine ⟨by omega,?_⟩
    rintro ⟨v,hv,hv'⟩; omega

theorem firstIndex {n : Nat} (t : Fin (n+1)) :
    (¬ ∃ u : Fin (n+1), u.val < t.val) ↔ t=0 := by
  constructor
  · intro h; apply Fin.ext; by_contra ne
    exact h ⟨0, by simp at *; omega⟩
  · rintro rfl; simp

theorem sumNext {p : Parameter} (t : Period p) (g : Period p → ℝ) :
    (∑ u : Period p, if (t.val < u.val ∧ ¬ ∃ v : Period p, t.val < v.val ∧ v.val < u.val)
      then g u else 0) = next g t := by
  classical
  simp only [nextIndex]
  unfold next
  split
  next h =>
    have he (u : Period p) : (u.val=t.val+1) ↔ u=(⟨t.val+1,h⟩ : Period p) := by
      constructor <;> intro e
      · exact Fin.ext e
      · exact congrArg Fin.val e
    simp only [he]; simp
  next h =>
    have he (u : Period p) : u.val ≠ t.val+1 := by have := u.isLt; omega
    simp [he]

theorem sumFirst {p : Parameter} (g : Period p → ℝ) :
    (∑ t : Period p, if ¬ (∃ u : Period p, u.val<t.val) then g t else 0) = g 0 := by
  classical
  simp only [firstIndex]; simp

theorem choiceUpper {p : Parameter} (d : Input p) (h : legal d) (S : Offer p) (j : Product p) (hj : j∈S) :
    d.choice S j ≤ 1 := by
  obtain ⟨hn,hs⟩ := h.2.2.2.2 S
  exact (Finset.single_le_sum (fun i hi => hn i hi) hj).trans hs

def candidateAt {p : Parameter} (d : Input p) (a : Plan p) (t : Period p) (x : Stock d) (S : Offer p) : Prop :=
  (∀ j ∈ S, ∀ i, d.consumption i j ≤ (x i).val) →
  (a.offset t + ∑ i, a.marginal t i * (x i).val) -
  (∑ u : Period p, if t.val < u.val ∧ ¬ ∃ v : Period p, t.val<v.val ∧ v.val<u.val then
    a.offset u + ∑ i, a.marginal u i * (((x i).val : ℝ) -
      ∑ j : Product p, if j∈S then d.arrival*d.choice S j*d.consumption i j else 0) else 0) ≥
  ∑ j : Product p, if j∈S then d.arrival*d.choice S j*d.fare j else 0

def candidateRows {p : Parameter} (d : Input p) (a : Plan p) : Prop :=
  ∀ t x S, candidateAt d a t x S

theorem nextLinear {p : Parameter} (t : Period p) (a : Plan p) (v : Leg p → ℝ) :
    next (fun u => a.offset u+∑ i, a.marginal u i*v i) t =
      next a.offset t + ∑ i, next (fun u => a.marginal u i) t * v i := by
  by_cases h : t.val+1 < p.extraPeriods+1 <;> simp [next,h]

theorem rowIff {p : Parameter} (d : Input p) (a : Plan p) : candidateRows d a ↔ rows d a := by
  classical
  have canon (t : Period p) (x : Stock d) (S : Offer p) :
      (a.offset t + ∑ i, a.marginal t i * (x i).val) -
      (∑ u : Period p, if t.val < u.val ∧ ¬ ∃ v : Period p, t.val<v.val ∧ v.val<u.val then
        a.offset u+∑ i, a.marginal u i*(((x i).val : ℝ) -
          ∑ j : Product p, if j∈S then d.arrival*d.choice S j*d.consumption i j else 0) else 0)
      = a.offset t - next a.offset t + ∑ i, (a.marginal t i * (x i).val -
          next (fun u => a.marginal u i) t * (((x i).val : ℝ) -
          ∑ j in S, d.arrival*d.choice S j*d.consumption i j)) := by
    rw [sumNext]
    simp only [Finset.sum_ite_mem, Finset.univ_inter]
    rw [nextLinear, Finset.sum_sub_distrib]
    ring
  unfold candidateRows candidateAt rows
  simp_rw [canon]
  simp only [Finset.sum_ite_mem,Finset.univ_inter]
  constructor
  · intro h t x S bound available
    let state : Stock d := fun i => ⟨x i,Nat.lt_succ_of_le (bound i)⟩
    exact h t state S available
  · intro h t x S available
    exact h t (fun i => (x i).val) S (fun i => Nat.le_of_lt_succ (x i).isLt) available

def nativeLegal {p : Parameter} (d : Input p) : Prop :=
  0 < p.legs ∧ 0 < p.products ∧ 0 < p.extraPeriods+1 ∧ 0 ≤ d.arrival ∧ d.arrival ≤ 1 ∧
    (∀ S j, j∈S → 0≤d.choice S j ∧ d.choice S j≤1) ∧
    (∀ S, (∑ j : Product p, if j∈S then d.choice S j else 0) ≤ 1)

theorem legalIff {p : Parameter} (d : Input p) : legal d ↔ nativeLegal d := by
  classical
  simp only [legal, nativeLegal, Finset.sum_ite_mem, Finset.univ_inter]
  constructor
  · intro h
    obtain ⟨I,N,h0,h1,probs⟩ := h
    exact ⟨I,N,by omega,h0,h1,fun S j hj => ⟨(probs S).1 j hj,choiceUpper d ⟨I,N,h0,h1,probs⟩ S j hj⟩,fun S => (probs S).2⟩
  · rintro ⟨I,N,_,h0,h1,pos,total⟩
    exact ⟨I,N,h0,h1,fun S => ⟨fun j hj => (pos S j hj).1, total S⟩⟩

def noPurchase {p : Parameter} (d : Input p) (S : Offer p) : ℝ :=
  1 - ∑ j : Product p, if j∈S then d.choice S j else 0
theorem noPurchaseUnique {p : Parameter} (d : Input p) (a : Offer p → ℝ) :
    (∀ S, a S=1-∑ j : Product p, if j∈S then d.choice S j else 0) ↔ a=noPurchase d := by
  exact ⟨fun h => funext h, fun h => h ▸ fun _ => rfl⟩

-- For arbitrary legal enumerations the inequalities differ only in their index sets.
theorem tableRows {p : Parameter} (d : Input p) {X A : Type}
    (stock : X → Stock d) (offer : A → Offer p) (hx : Function.Surjective stock)
    (ha : Function.Surjective offer) (row : Stock d → Offer p → Prop) :
    (∀ x a, row (stock x) (offer a)) ↔ ∀ x a, row x a := by
  constructor
  · intro h x a
    obtain ⟨u,rfl⟩ := hx x
    obtain ⟨v,rfl⟩ := ha a
    exact h u v
  · intro h x a; exact h _ _

-- The submitted predecessor test uses the order of the period labels, not their spacing.
theorem sortedLabels (labels : Finset ℤ) (p : Parameter) (hc : labels.card=p.extraPeriods+1) :
    ∃ e : Period p ≃o {z // z∈labels}, ∀ g : {z // z∈labels} → ℝ,
      (∑ i : Period p, g (e i)) = ∑ z, g z := by
  let e := labels.orderIsoOfFin hc
  exact ⟨e,fun g => e.toEquiv.sum_comp g⟩

-- Any table with an exhaustive unique offer index can be transported in both directions,
-- including the full conditional choice table (unused off-offer cells may be kept).
theorem lookupTransfer {A S J : Type} (e : A ≃ S) (P : A → J → ℝ) :
    ∃ Q : S → J → ℝ, ∀ a j, Q (e a) j = P a j := by
  exact ⟨fun s => P (e.symm s),fun a j => by simp⟩

theorem canonicalTables {p : Parameter} (d : Input p) :
    (Fintype.card (Stock d) = ∏ i, (d.capacity i+1)) ∧
    (Fintype.card (Offer p) = ∏ _j : Product p, 2) := by
  classical
  exact ⟨by simp [Stock,Fintype.card_pi], by simp [Offer,Fintype.card_finset]⟩

def candidate (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Plan p
  accepts := nativeLegal
  feasible := candidateRows
  observe := fun _ x => x
  value := fun d a => ∑ t : Period p, if ¬ ∃ u : Period p, u.val<t.val then
    a.offset t + ∑ i, a.marginal t i*d.capacity i else 0
  sense := .min

theorem wholeCertificate (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun _ x => x) (fun _ x => x) rfl legalIff
  · intro d _ x hx; exact ⟨(rowIff d x).mpr hx,rfl,sumFirst (p:=p) (fun t => x.offset t+∑ i, x.marginal t i*d.capacity i)⟩
  · intro d _ x hx; exact ⟨(rowIff d x).mp hx,rfl,(sumFirst (p:=p) (fun t => x.offset t+∑ i, x.marginal t i*d.capacity i)).symm⟩
def enumerated (p : Parameter) {X A : Input p → Type}
    (stock : (d : Input p) → X d → Stock d) (offer : (d : Input p) → A d → Offer p) :
    ModelJudge.Model (Input p) (Plan p) ℝ :=
  { candidate p with feasible := fun d a => ∀ t x S, candidateAt d a t (stock d x) (offer d S) }

theorem enumeratedCertificate (p : Parameter) {X A : Input p → Type}
    (stock : (d : Input p) → X d → Stock d) (offer : (d : Input p) → A d → Offer p)
    (hx : ∀ d, Function.Surjective (stock d)) (hs : ∀ d, Function.Surjective (offer d)) :
    ModelJudge.Equivalent (model p) (enumerated p stock offer) := by
  have rowsEq (d : Input p) (a : Plan p) :
      (enumerated p stock offer).feasible d a ↔ (candidate p).feasible d a := by
    change (∀ t x S, candidateAt d a t (stock d x) (offer d S)) ↔ ∀ t x S, candidateAt d a t x S
    exact forall_congr' (fun t => tableRows d (stock d) (offer d) (hx d) (hs d) (candidateAt d a t))
  apply NativeTransfer.ofPlanPredicates (model p) (enumerated p stock offer)
    (fun _ x => x) (fun _ x => x) rfl legalIff
  · intro d _ x h
    exact ⟨(rowsEq d x).mpr ((rowIff d x).mpr h),rfl,
      sumFirst (p:=p) (fun t => x.offset t+∑ i, x.marginal t i*d.capacity i)⟩
  · intro d _ x h
    exact ⟨(rowIff d x).mp ((rowsEq d x).mp h),rfl,
      (sumFirst (p:=p) (fun t => x.offset t+∑ i, x.marginal t i*d.capacity i)).symm⟩
#print axioms enumeratedCertificate
#print axioms wholeCertificate
#print axioms inventoriesComplete
#print axioms offersComplete
#print axioms noPurchaseUnique
#print axioms tableRows
#print axioms sortedLabels
#print axioms lookupTransfer
#print axioms canonicalTables
end
end NativeAirline
