import Proof
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 8600000
noncomputable section
open PhysicalFreight
namespace Strict34

-- All moves are off-diagonal. The input checker permits a catalog action
-- shipping two units on a capacity-one arc. The reference excludes that
-- choice at decision time. The submission checks stock only.
abbrev p : Parameter := ⟨2,0,1,1⟩
def idle : Move p := fun _ _ _ _ => 0
def ship : Move p := fun i j k _ => if i ≠ j ∧ j = k then 2 else 0
def cargo2 : Cargo p := fun i j _ => if i = j then 0 else 2
def d : Input p :=
  ⟨fun _ => 0,fun _ => cargo2,0,fun _ i j => if i = j then 0 else 1,
    fun _ _ => 1,fun _ j => (j,j),fun _ => {idle,ship},fun _ _ => 0,fun _ _ => cargo2,
    fun _ _ => 1,fun i j => if i = j then 0 else 1,fun _ i j => if i = j then 0 else 1,
    1,1,0,0,1/2⟩
def x : Decision p × (S p → ℝ) := ⟨fun _ => ship,fun _ => 8⟩

private theorem pathLB (zs : List (I p)) (i j : I p) (c : ℝ)
    (h : flatPath d zs i j c) : d.shortest i j ≤ c := by
  induction zs generalizing i c with
  | nil =>
    rw [flatPath] at h
    simp [d,h.1,h.2]
  | cons z zs ih =>
    rw [flatPath] at h
    have e := ih z _ h.2
    change (if z = j then (0:ℝ) else 1) ≤ c - 1 at e
    change (if i = j then (0:ℝ) else 1) ≤ c
    split <;> split at e <;> linarith

private theorem metric : metricOK d := by
  constructor
  · intro t i j
    change paths d (if i = j then 0 else 1) t i j ∧
      ∀ n, paths d n t i j → (if i = j then 0 else 1) ≤ n
    by_cases e : i = j
    · rw [if_pos e]
      exact ⟨by rw [paths]; exact e,fun _ _ => Nat.zero_le _⟩
    rw [if_neg e]
    constructor
    · rw [paths]
      exact ⟨j,Or.inr (by simp [d,e]),by rw [paths]⟩
    · intro n h
      cases n with
      | zero => rw [paths] at h; contradiction
      | succ n => exact Nat.zero_lt_succ _
  · intro i j
    refine ⟨?_,fun zs c => pathLB zs i j c⟩
    by_cases e : i = j
    · exact ⟨[],by simp [flatPath,d,e]⟩
    · exact ⟨[j],by rw [flatPath,flatPath]; exact ⟨⟨0,by simp [d,e]⟩,rfl,by simp [d,e]⟩⟩

private theorem reset (s : S p) (a : Move p) (i dest : I p) (l : Day p) :
    carry d s a i dest l = 0 := by
  by_cases e : i = dest
  · rw [e,noDestinationCarry]
  · have h : outsourced d (d.day s) i dest l := by
      simp [outsourced,d,age,p,e]
    simp [carry,h]

private theorem accepted : (model p).accepts d := by
  refine ⟨by norm_num [d],by norm_num [d],metric,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · exact ⟨rfl,0,rfl⟩
  · exact fun i j _ => Subsingleton.elim i j
  · exact fun _ => ⟨0,rfl,rfl⟩
  · intro s a _
    exact ⟨fun _ => ⟨0,rfl,fun i dest l => by rw [reset]; simp [d]⟩,
      fun i dest l h => False.elim (Nat.lt_irrefl 0 (reset s a i dest l ▸ h))⟩
  · exact fun s => ⟨s,⟨rfl,0,rfl⟩,.refl⟩
  · intro t
    refine ⟨by norm_num [p,d,O,Fin.sum_univ_succ],fun _ => by norm_num [d],?_⟩
    change idle ∈ ({idle,ship} : Finset (Move p))
    exact Finset.mem_insert_self _ _
  · intro t i; simp [d]
  · intro t o i j l h
    exact ⟨fun e => by simp [d,cargo2,e] at h,Subsingleton.elim (α:=Fin 1) t _⟩
  · intro s i l; simp [d,cargo2]

-- The discrepancy changes the value, even if a comparison ignores
-- how the feasible plans themselves are represented.
private theorem zeroValue (y : Policy p) (hy : (model p).feasible d y) :
    y.worth 0 = 0 := by
  have ha := (hy 0).1
  have hm : y.choose 0 ∈ ({idle,ship} : Finset (Move p)) := ha.1
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  have hz : y.choose 0 = idle := by
    rcases hm with h|h
    · exact h
    have bad := ha.2.2.1 0 1
    rw [h] at bad
    norm_num [p,d,ship,I,Day,Fin.sum_univ_succ] at bad
  have hr : reward d 0 idle = 0 := by
    norm_num [reward,flow,p,d,cargo2,idle,I,Day,Fin.sum_univ_succ]
  obtain ⟨z,hz'⟩ := Freight.single d accepted 0 _ ha 0
  have hv : y.worth 0 = reward d 0 (y.choose 0) + d.discount *
      (∑ o : O p, d.mass (next (d.day 0)) o *
        ∑ z : S p, if successor d 0 (y.choose 0) o z then y.worth z else 0) := (hy 0).2
  have ho : ∀ o : O p, o = 0 := fun o => Subsingleton.elim o _
  rw [Finset.sum_eq_single 0, hz', Subsingleton.elim z 0, hz, hr] at hv
  · change y.worth 0 = 0 + 1/2 * (1 * y.worth 0) at hv
    linarith
  · exact fun o _ h => False.elim (h (ho o))
  · simp

private theorem immediate (s : S p) (a : Move p) (t : Day p) :
    Freight.R d x.2 s a t = (∑ z : I p, Freight.units d s a z z 0) + 4 := by
  have succ (o : O p) (u : S p) : Freight.succR d s a t o u := by
    refine ⟨Subsingleton.elim (α:=Fin 1) _ _,?_⟩
    intro j z l
    have h : ¬ (j ≠ z ∧ ¬ (j ≠ z ∧ Freight.delay d (d.day s) z l + d.minDays t j z ≥ (d.threshold:ℝ))) := by
      intro h
      apply h.2
      refine ⟨h.1,?_⟩
      rw [Subsingleton.elim (α:=Fin 1) l 0]
      norm_num [Freight.delay, Freight.elapsed, d,h.1]
    rw [if_neg h,zero_add]
    rfl
  have gain : Freight.gain d s a t = (∑ z : I p, Freight.units d s a z z 0) := by
    simp only [Freight.gain,show d.outCost = 0 from rfl,show d.lateCost = 0 from rfl,
      show d.unitRevenue = 1 from rfl,zero_mul,sub_zero,one_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_eq_single 0
      (fun l _ e => False.elim (e (Subsingleton.elim (α:=Fin 1) l _))) (by simp)
  rw [Freight.R,gain]
  simp only [if_pos (succ _ _)]
  norm_num [x,p,d,O,S,Fin.sum_univ_succ]

private theorem shipBest (s : S p) (t : Day p) : Freight.R d x.2 s ship t = 8 := by
  rw [immediate]
  norm_num [p,d,cargo2,ship,Freight.units,Freight.moved,I,Fin.sum_univ_succ]

theorem separate : ¬ ∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  have hx : (submitted p).feasible d x := by
    refine ⟨fun s => ⟨?_,?_⟩,?_,?_⟩
    · change ship ∈ ({idle,ship} : Finset (Move p))
      simp
    · norm_num [p,x,d,cargo2,ship,Fin.forall_fin_succ,Fin.sum_univ_succ]
    · exact fun s t _ => (shipBest s t).symm
    · intro s t a h
      change Freight.R d x.2 s a t ≤ 8
      have hm : a ∈ ({idle,ship} : Finset (Move p)) := h.2.1
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with rfl|rfl
      · rw [immediate]
        norm_num [p,d,cargo2,idle,Freight.units,Freight.moved,I,Fin.sum_univ_succ]
      · exact le_of_eq (shipBest s t)
  intro h
  obtain ⟨y,hy,_,hv⟩ := ((h p).2 d accepted _ _).mpr ⟨x,hx,rfl,rfl⟩
  change y.worth 0 = 8 at hv
  rw [zeroValue y hy] at hv
  norm_num at hv

end Strict34
end
#print axioms Strict34.separate
