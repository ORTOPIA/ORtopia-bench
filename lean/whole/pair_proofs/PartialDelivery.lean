import PlanGraph
import Submission
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
open AllocationVariants PlanGraph Classical
open scoped BigOperators
namespace PartialDelivery
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
variable {n : ℕ} {d : Input n}
theorem normalize (ok : accepts d) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    tsum (fun k => d.mass k * f k) = series (fun k => d.mass k * f k) := by
  let g := fun k => d.mass k * f k
  have hn (i : ℕ) : 0 ≤ g i := mul_nonneg (ok.2.2.2.2.1 i) (hf i).1
  have hb (m : ℕ) : (∑ k : Fin m, g k) ≤ 1 := by
    refine le_trans ?_ (ok.2.2.2.2.2.1 m)
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (ok.2.2.2.2.1 i) (hf i).2
  have hs : Summable g := by
    apply summable_of_sum_range_le hn (c := 1)
    intro m
    rw [← Fin.sum_univ_eq_sum_range]
    exact hb m
  change tsum g = series g
  unfold series
  apply le_antisymm
  · apply le_of_tendsto hs.hasSum.tendsto_sum_nat
    apply Filter.eventually_of_forall
    intro m
    rw [← Fin.sum_univ_eq_sum_range]
    apply le_csSup _ (Set.mem_range_self m)
    exact ⟨1,by rintro _ ⟨k,rfl⟩; exact hb k⟩
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨m,rfl⟩
    dsimp only
    rw [Fin.sum_univ_eq_sum_range g m]
    exact sum_le_tsum _ (fun i _ => hn i) hs
def outcomes (q a : ℝ) (f : ℝ → ℝ) : Set ℝ :=
  {v | ∃ x : ℝ, 0 ≤ x ∧ x ≤ min a q ∧ v = min (x/a) (f (q-x))}
def step (d : Input n) (f : ℝ → ℝ) (q : ℝ) :=
  ∑' k : ℕ, d.mass k * sSup (outcomes q (k+1 : ℕ) f)
def serve (d : Input n) (r : Route n) := r.foldr (fun _ f => step d f) (fun _ => 1)
theorem bracket (q a : ℝ) (f : ℝ → ℝ) (hq : 0 ≤ q) (ha : 0 < a) (hf : 0 ≤ f q) :
    0 ≤ sSup (outcomes q a f) ∧ sSup (outcomes q a f) ≤ 1 := by
  have zero : 0 ∈ outcomes q a f := by
    refine ⟨0,le_rfl,le_min ha.le hq,?_⟩
    simp [min_eq_left hf]
  have hi : ∀ v ∈ outcomes q a f, v ≤ (1:ℝ) := by
    rintro v ⟨x,_,hx,rfl⟩
    exact (min_le_left _ _).trans ((div_le_one ha).mpr (le_min_iff.mp hx).1)
  exact ⟨le_csSup ⟨1,hi⟩ zero,csSup_le ⟨0,zero⟩ hi⟩
theorem terminal (q a : ℝ) (hq : 0 ≤ q) (ha : 0 < a) :
    sSup (outcomes q a (fun _ => 1)) = min q a / a := by
  have reached : min q a / a ∈ outcomes q a (fun _ => 1) := by
    refine ⟨min q a,le_min hq ha.le,(min_comm _ _).le,?_⟩
    exact (min_eq_left ((div_le_one ha).mpr (min_le_right _ _))).symm
  have hi : ∀ v ∈ outcomes q a (fun _ => 1), v ≤ min q a / a := by
    rintro v ⟨x,_,hx,rfl⟩
    rw [min_comm] at hx
    exact (min_le_left _ _).trans (div_le_div_of_nonneg_right hx ha.le)
  exact le_antisymm (csSup_le ⟨_,reached⟩ hi) (le_csSup ⟨_,hi⟩ reached)
theorem positive (k : ℕ) : (0:ℝ) < (↑(k+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
theorem route (ok : accepts d) (r : Route n) (q : ℝ) (hq : 0 ≤ q) :
    0 ≤ serve d r q ∧ serve d r q = continuation .divisible d r.length q := by
  induction r generalizing q with
  | nil => simp [serve,continuation]
  | cons a r ih =>
    have bound (k : ℕ) := bracket q (↑(k+1 : ℕ)) (serve d r) hq (positive k) (ih q hq).1
    change 0 ≤ step d (serve d r) q ∧ step d (serve d r) q = _
    constructor
    · exact tsum_nonneg fun k => mul_nonneg (ok.2.2.2.2.1 k) (bound k).1
    · unfold step
      rw [normalize ok _ bound]
      cases r with
      | nil =>
        rw [List.length_cons,List.length_nil,continuation]
        refine congrArg series (funext fun k => ?_)
        exact congrArg (fun z => d.mass k * z) (terminal q _ hq (positive k))
      | cons b r =>
        rw [List.length_cons,List.length_cons,continuation]
        refine congrArg series (funext fun k => ?_)
        refine congrArg (fun z => d.mass k * z) (congrArg sSup ?_)
        ext v
        constructor
        · rintro ⟨x,hx,lim,ev⟩
          have hq' := (le_min_iff.mp lim).2
          refine ⟨x,⟨hx,lim.trans (min_comm _ _).le,trivial⟩,?_⟩
          rw [(ih (q-x) (sub_nonneg.mpr hq')).2] at ev
          exact ev
        · rintro ⟨x,⟨hx,lim,_⟩,ev⟩
          have hq' := (le_min_iff.mp lim).1
          refine ⟨x,hx,lim.trans (min_comm _ _).le,?_⟩
          rw [(ih (q-x) (sub_nonneg.mpr hq')).2]
          exact ev
def carry (d : Input n) (r : Route n) : Node n × ℝ :=
  r.foldr (fun v acc => (some v, d.cost (some v) acc.1 + acc.2)) (none,0)
theorem cost (d : Input n) (r : Route n) (u : Node n) :
    travel d u r = d.cost u (carry d r).1 + (carry d r).2 := by
  induction r generalizing u with
  | nil => simp [travel,carry]
  | cons a r ih =>
    rw [travel,ih (some a)]
    rfl
theorem coverage (x : Plan n) (j : Fin n) :
    (x.filter fun r => j ∈ r).card = 1 ↔ (∑ r in x, if j ∈ r then (1:ℝ) else 0) = 1 := by
  rw [Finset.sum_boole]
  exact_mod_cast Iff.rfl
theorem constraints (ok : accepts d) (x : Plan n) :
    (model .divisible n).feasible d x ↔ (submitted n).feasible d x := by
  constructor
  · rintro ⟨legal,cover⟩
    refine ⟨?_,?_,fun j => (coverage x j).mp (cover j),?_⟩
    · intro r hr
      obtain ⟨hne,hnd,_⟩ := legal r hr
      have hn : r.length ≠ 0 := fun he => hne (List.length_eq_zero.mp he)
      refine ⟨by omega,?_,hnd⟩
      simpa using hnd.length_le_card
    · intro r hr
      change d.target ≤ serve d r d.capacity
      rw [(route ok r _ ok.2.1).2]
      exact (legal r hr).2.2
    · let j : Fin n := ⟨0,ok.1⟩
      rw [← cover j]
      exact Finset.card_le_card (Finset.filter_subset _ x)
  · rintro ⟨legal,level,cover,_⟩
    refine ⟨?_,fun j => (coverage x j).mpr (cover j)⟩
    intro r hr
    obtain ⟨hl,_,hnd⟩ := legal r hr
    refine ⟨by intro he; subst r; simp at hl,hnd,?_⟩
    rw [← (route ok r _ ok.2.1).2]
    exact level r hr
theorem objective (d : Input n) (x : Plan n) :
    (model .divisible n).value d x = (submitted n).value d x :=
  Finset.sum_congr rfl (fun r _ => cost d r none)
theorem equivalent (n : ℕ) : Equivalent (model .divisible n) (submitted n) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨x,(constraints ok x).mp hx,rfl,(objective d x).symm⟩
  · intro d ok x hx
    exact ⟨x,(constraints ok x).mpr hx,rfl,objective d x⟩
theorem full : ∃ r : AllocationRule, ∀ n, Equivalent (model r n) (submitted n) :=
  ⟨.divisible,equivalent⟩
end
end PartialDelivery
#print axioms PartialDelivery.normalize
#print axioms PartialDelivery.bracket
#print axioms PartialDelivery.terminal
#print axioms PartialDelivery.positive
#print axioms PartialDelivery.route
#print axioms PartialDelivery.cost
#print axioms PartialDelivery.coverage
#print axioms PartialDelivery.constraints
#print axioms PartialDelivery.objective
#print axioms PartialDelivery.equivalent
#print axioms PartialDelivery.full
