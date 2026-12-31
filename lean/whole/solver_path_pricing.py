"""Transfer service pricing from simple paths to their arc incidence vectors.

A simple path has no repeated heads, so summing its waiting times
commutes with the set representation. A nonempty finite frequency
menu attains the supremum. The unit choice, positive demand and bounds
then justify redundant caps, conditional prices and the load identity.
"""

IMPORTS = ("Mathlib.Data.Real.Archimedean",
           "Mathlib.Algebra.BigOperators.Fin",
           "Mathlib.Algebra.Order.BigOperators.Group.Finset",
           "Mathlib.Tactic.Linarith",
           "Mathlib.Tactic.NormNum",
           "Mathlib.Tactic.Ring")


def applicable(reference, compiled):
    return (compiled.get("observe") == "x"
            and all("private def " + t + " " in reference for t in (
                "bit", "loadOn", "frequency", "waiting", "maxWait", "simplePath"))
            and all(t in compiled.get("feasible", "") for t in (
                ".assigned", ".chooseFreq", ".outsideChosen", ".rivalChosen",
                ".competitor", ".marginalCost", ".truck", ".path", "List.toFinset", "sSup")))


def source(reference, compiled):
    return _PROOF


_PROOF = """
open WholeReference
open scoped BigOperators
open private bit loadOn frequency waiting maxWait simplePath from WholeReference
namespace Pricing
variable {p : GParam} (d : GInput p) (x : GPlan p)

private theorem oneBound (b : Bool) :
    0 ≤ (if b then 1 else 0 : Nat) ∧ (if b then 1 else 0 : Nat) ≤ 1 := by
  cases b <;> simp
private theorem cap {v a : ℝ} (h : 0 < a) (b : Bool) (hv : v ≤ a * bit b) : v ≤ a := by
  cases b <;> simp [bit] at hv <;> linarith
private theorem trigger {v a : ℝ} (b : Bool) (lo : 0 ≤ v) (hi : v ≤ a) :
    a - v ≤ a * (1-bit b) ↔ (b = true → v = a) := by
  cases b
  · simpa [bit] using lo
  · simp [bit]
    constructor <;> intro <;> linarith
private theorem unit (a : A p) :
    (∑ i, bit (x.chooseFreq a i)) = 1 ↔
      (∑ i, if x.chooseFreq a i then (1:Nat) else 0) = 1 := by
  rw [← Nat.cast_inj (R := ℝ) (m := ∑ i, if x.chooseFreq a i then 1 else 0)]
  simp [Nat.cast_ite,bit]
private theorem freq (a : A p) :
    ((∑ i, d.freq a i * (if x.chooseFreq a i then (1:Nat) else 0) : Nat) : ℝ) =
    frequency d x a := by simp only [frequency,bit,Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero]
private theorem loaded (a : A p) :
    (∑ k, ∑ l, (if a ∈ (d.path k l).toFinset then (1:ℝ) else 0) * x.volume k l) =
      loadOn d x a := by simp [loadOn,ite_mul]
private theorem waitV (a : A p) (i : F a) :
    (if d.truck a then (0:ℝ) else 720/(2*(d.freq a i : ℝ))) = waiting d a i := rfl
private theorem maxed (hd : (gold p).accepts d) (a : A p) :
    sSup {z : ℝ | ∃ i, z = waiting d a i} = maxWait d a := by
  let S := {z : ℝ | ∃ i, z = waiting d a i}
  have h : (Finset.univ : Finset (F a)).Nonempty := ⟨⟨0,(hd.1 a).1⟩,Finset.mem_univ _⟩
  obtain ⟨i,_,v⟩ := Finset.exists_max_image _ (waiting d a) h
  have h0 : ∃ z : ℝ, (∃ j, z = waiting d a j) ∧ ∀ j, waiting d a j ≤ z :=
    ⟨_,⟨i,rfl⟩,fun j => v j (Finset.mem_univ _)⟩
  have H : IsGreatest S (maxWait d a) := by
    obtain ⟨m,u⟩ := Classical.epsilon_spec h0
    exact ⟨m,fun _ ⟨j,e⟩ => e.symm ▸ u j⟩
  exact H.csSup_eq
private theorem listSum (l : List (A p)) (f : A p → ℝ) (h : l.Nodup) :
    (∑ a, (if a ∈ l.toFinset then (1:ℝ) else 0)*f a) = (l.map f).sum := by
  simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
  have e : Finset.univ.filter (fun a => a ∈ l.toFinset) = l.toFinset := by
    ext
    simp
  rw [e]
  clear e
  induction l with
  | nil => simp
  | cons a t ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hn),ih ht]
    simp
private theorem pathSum (hd : (gold p).accepts d) (k : K p) (l : L k) (f : A p → ℝ) :
    (∑ a, (if a ∈ (d.path k l).toFinset then (1:ℝ) else 0)*f a) =
      ((d.path k l).map f).sum := by
  have ok := ((hd.2 k).2.1 (d.path k l)).mp ⟨l,rfl⟩
  exact listSum _ _ (List.Nodup.of_map d.head (List.nodup_cons.mp ok.2).2)

end Pricing
open Pricing
def finding : Pilot.Finding (∀ p, PlanGraph.Equivalent (gold p) (submitted p)) := by
  first
  | ortopia_try 4200000 =>
    apply Pilot.Finding.equivalent
    intro p
    refine (fun (rows : ∀ d (x : GPlan p), (gold p).accepts d →
        ((gold p).feasible d x ↔ (submitted p).feasible d x))
        (cost : ∀ d (x : GPlan p), (gold p).value d x = (submitted p).value d x) =>
        ?_) ?rows ?cost
    case cost =>
      intro d x
      dsimp only [gold,WholeReference.model,submitted]
      simp only [loaded, freq,Finset.sum_add_distrib,← Finset.mul_sum]
      simp only [waiting,bit]
      ring
    case rows =>
      intro d x hd
      dsimp only [gold,WholeReference.model,submitted]
      simp only [loaded, freq, waitV, maxed d hd, pathSum d hd]
      simp only [List.mem_toFinset,
        add_assoc, Fin.isLt, if_true, mul_one,true_and,and_true, Bool.not_eq_true]
      constructor
      · rintro ⟨ha,hk,hp,hv⟩
        refine ⟨fun _ _ => oneBound _,fun _ _ => oneBound _,fun _ => oneBound _,fun _ => oneBound _,
          fun a => (unit x a).mp (ha a).1,fun _ _ => (oneBound _).2,?_,fun k => (hk k).1,?_,?_,?_,?_,
          fun _ _ => (oneBound _).2,?_,?_,?_,?_,fun a => (ha a).2,?_,?_,?_,?_⟩
        · intro a
          refine le_trans (le_of_eq ((unit x a).mp (ha a).1).symm) ?_
          apply Finset.sum_le_sum
          intro i _
          have pos := (hd.1 a).2.2 i
          cases h : x.chooseFreq a i <;> simp <;> omega
        · intro k l
          obtain ⟨lo,hi,_⟩ := hp k l
          exact ⟨lo,cap (hd.2 k).2.2.1 _ hi,hi⟩
        · intro k
          obtain ⟨_,lo,hi,_⟩ := hk k
          exact ⟨lo,cap (hd.2 k).2.2.1 _ hi,hi⟩
        · intro k
          cases h : p.competitor k with
          | true =>
            obtain ⟨_,lo,hi,_⟩ := (hk k).2.2.2.2.2.2.1 h
            exact ⟨lo,cap (hd.2 k).2.2.1 _ hi,hi⟩
          | false =>
            obtain ⟨e,u⟩ := (hk k).2.2.2.2.2.2.2 h
            simp [e,u,(hd.2 k).2.2.1.le]
        · intro k
          cases h : p.competitor k with
          | true => exact (oneBound _).2
          | false => simp [((hk k).2.2.2.2.2.2.2 h).1]
        · intro k l
          obtain ⟨_,_,lo,hi,_⟩ := hp k l
          exact ⟨lo,hi,hi⟩
        · intro k
          obtain ⟨_,_,_,_,lo,hi,r,_⟩ := hk k
          exact ⟨lo,hi,fun e => (r e).1⟩
        · intro k
          obtain ⟨_,_,_,b,lo,hi,_⟩ := hk k
          exact (trigger _ lo hi).mp b
        · intro k e
          obtain ⟨_,_,_,_,lo,_,r,s⟩ := hk k
          cases h : p.competitor k with
          | false => simp [(s h).1] at e
          | true => exact (trigger _ lo (r h).1).mp (r h).2.2.2 e
        · exact fun k l => (hp k l).2.2.2.2
        · intro k l a i
          have hh := hv k l a i
          have dem := (hd.2 k).2.2.1
          have vol := cap dem _ (hp k l).2.1
          split at hh
          · exact ⟨hh.1,hh.2.1.trans vol,hh.2.1,hh.2.2.1⟩
          · simp only [hh]
            refine ⟨le_rfl,dem.le,(hp k l).1,?_⟩
            cases x.chooseFreq a i <;> simp [dem.le]
        · intro k l a i
          have hh := hv k l a i
          have vol := cap (hd.2 k).2.2.1 _ (hp k l).2.1
          by_cases e : a ∈ d.path k l <;> cases t : d.truck a <;>
            simp [e,t] at hh ⊢
          all_goals first | exact hh.2.1.trans vol | exact hh.le
        · intro k l a i g
          have hh := hv k l a i
          rw [if_pos g] at hh
          exact hh.2.2.2
      · rintro ⟨_,_,_,_,one,_,_,bal,vol,out,riv,allow,_,price,mc,eo,er,load,time,aux,ub,lb⟩
        refine ⟨fun a => ⟨(unit x a).mpr (one a),load a⟩,?_,?_,?_⟩
        · intro k
          obtain ⟨lo,hi,b⟩ := mc k
          refine ⟨bal k,(out k).1,(out k).2.2,(trigger _ lo hi).mpr (eo k),lo,hi,?_,?_⟩
          · exact fun e => ⟨b e,(riv k).1,(riv k).2.2,(trigger _ lo (b e)).mpr (er k)⟩
          · intro h
            have z := allow k
            have r : x.rivalChosen k = false := by
              cases e : x.rivalChosen k <;> simp [h,e] at z ⊢
            have u := (riv k).2.2
            simp [r] at u
            exact ⟨r,le_antisymm u (riv k).1⟩
        · exact fun k l => ⟨(vol k l).1,(vol k l).2.2,(price k l).1,(price k l).2.1,time k l⟩
        · intro k l a i
          obtain ⟨lo,_,u,v⟩ := aux k l a i
          split
          · rename_i g
            exact ⟨lo,u,v,lb k l a i g⟩
          · rename_i g
            have w := ub k l a i
            apply le_antisymm _ lo
            by_cases e : a ∈ d.path k l <;> cases t : d.truck a <;>
              simp [t,e] at g w
            all_goals exact w
    apply PlanGraph.equivalentOfTransfers
    · rfl
    · exact fun d hd x h => ⟨x,(rows d x hd).mp h,rfl,(cost d x).symm⟩
    · exact fun d hd x h => ⟨x,(rows d x hd).mpr h,rfl,cost d x⟩
  | exact .unknown
#print axioms finding
#reduce finding.status
end
"""
