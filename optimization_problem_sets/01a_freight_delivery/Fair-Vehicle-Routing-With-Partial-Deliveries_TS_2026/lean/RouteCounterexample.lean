import AllocationVariants
import ConditionalReformulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace RouteCounterexample
open AllocationVariants
open scoped BigOperators
noncomputable section

private theorem spike (v : ℝ) (hv : 0 ≤ v) :
    series (fun k : Nat => if k=0 then v else 0) = v := by
  let f := fun n : Nat => ∑ i : Fin n, if i.val=0 then v else 0
  have next (n : Nat) : f (n+1) = v := by simp [f, Fin.sum_univ_succ, Fin.succ]
  have has : v ∈ Set.range f := ⟨1, next 0⟩
  have bounds (z : ℝ) (hz : z ∈ Set.range f) : z ≤ v := by
    obtain ⟨n,rfl⟩ := hz
    cases n with
    | zero => simpa [f] using hv
    | succ n => exact (next n).le
  exact le_antisymm (csSup_le ⟨v,has⟩ bounds) (le_csSup ⟨v,bounds⟩ has)

def data : Input 2 := ⟨fun _ _ => 0, 1, 1/2, fun k => if k=0 then 1 else 0, 1⟩

private theorem expectOne (g : Nat → ℝ) (h : 0 ≤ g 0) :
    series (fun k => data.mass k * g k) = g 0 := by
  have same : (fun k => data.mass k * g k) = (fun k : Nat => if k=0 then g 0 else 0) := by
    funext k
    by_cases hk : k=0 <;> simp [hk,data]
  rw [same,spike _ h]

theorem data_legal : accepts data := by
  have partialMass (n : Nat) : (∑ i : Fin n, data.mass i.val) ≤ 1 := by
    cases n with
    | zero => norm_num
    | succ n => rw [Fin.sum_univ_succ]; simp [data,Fin.succ]
  have meanTerm (k : Nat) : data.mass k * (k+1 : Nat) = data.mass k := by
    by_cases h : k=0 <;> simp [data,h]
  refine ⟨by decide,by norm_num [data],by norm_num [data],by norm_num [data],?_,partialMass,?_,?_,?_⟩
  · intro k; by_cases hk : k=0 <;> simp [data,hk]
  · exact spike 1 (by norm_num)
  · simpa only [meanTerm] using partialMass
  · simpa only [meanTerm] using spike 1 (by norm_num)

private theorem lastCustomer (rule : AllocationRule) (q : ℝ) (hq : 0 ≤ q) :
    continuation rule data 1 q = min q 1 := by
  unfold continuation
  rw [expectOne]
  · norm_num
  · simpa using (le_min hq zero_le_one : 0 ≤ min q 1)

private def rewards (rule : AllocationRule) (k : Nat) : Set ℝ := {v | ∃ x : ℝ,
  allowed rule 1 (k+1 : Nat) x ∧ v = min (x/(k+1 : Nat)) (continuation rule data 1 (1-x))}

private theorem rewardAt (rule : AllocationRule) (x : ℝ) (hx : allowed rule 1 1 x) :
    min x (1-x) ∈ rewards rule 0 := by
  have lo := hx.1
  have hi : x ≤ 1 := le_trans hx.2.1 (min_le_left _ _)
  refine ⟨x, by simpa using hx, ?_⟩
  rw [lastCustomer _ _ (by linarith), min_eq_left (show 1-x ≤ 1 by linarith)]
  norm_num

private theorem rewardOf (rule : AllocationRule) {v : ℝ} (hv : v ∈ rewards rule 0) :
    ∃ x, allowed rule 1 1 x ∧ v=min x (1-x) := by
  obtain ⟨x, hx, rfl⟩ := hv
  have ha : allowed rule 1 1 x := by simpa using hx
  have hi : x ≤ 1 := le_trans ha.2.1 (min_le_left _ _)
  refine ⟨x,ha,?_⟩
  rw [lastCustomer _ _ (by linarith), min_eq_left (show 1-x ≤ 1 by linarith [ha.1])]
  norm_num

private theorem divisibleValue : sSup (rewards .divisible 0) = 1/2 := by
  have has : (1/2 : ℝ) ∈ rewards .divisible 0 := by
    convert rewardAt .divisible (1/2) divisible_split using 1
    norm_num
  have bound (v : ℝ) (hv : v ∈ rewards .divisible 0) : v ≤ 1/2 := by
    obtain ⟨x,_,rfl⟩ := rewardOf _ hv
    by_cases h : x ≤ 1/2
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)
  exact le_antisymm (csSup_le ⟨_,has⟩ bound) (le_csSup ⟨_,bound⟩ has)

private theorem integralValue : sSup (rewards .wholeUnits 0) = 0 := by
  have has : (0 : ℝ) ∈ rewards .wholeUnits 0 := by
    have a : allowed .wholeUnits 1 1 0 := ⟨le_rfl,by norm_num,0,by norm_num⟩
    convert rewardAt .wholeUnits 0 a using 1
    norm_num
  have bound (v : ℝ) (hv : v ∈ rewards .wholeUnits 0) : v ≤ 0 := by
    obtain ⟨x,ha,rfl⟩ := rewardOf _ hv
    obtain ⟨k,rfl⟩ := ha.2.2
    cases k with
    | zero => norm_num
    | succ n => exact le_trans (min_le_right _ _) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  exact le_antisymm (csSup_le ⟨_,has⟩ bound) (le_csSup ⟨_,bound⟩ has)

theorem splitChangesRouteValue :
    continuation .divisible data 2 1 = 1/2 ∧ continuation .wholeUnits data 2 1 = 0 := by
  constructor
  · change series (fun k => data.mass k * sSup (rewards .divisible k)) = _
    rw [expectOne,divisibleValue]
    rw [divisibleValue]; norm_num
  · change series (fun k => data.mass k * sSup (rewards .wholeUnits k)) = _
    rw [expectOne,integralValue]
    rw [integralValue]

def plan : Plan 2 := {[(0 : Fin 2), (1 : Fin 2)]}

theorem continuousPlan : (model .divisible 2).feasible data plan := by
  constructor
  · intro r hr
    have h : r = [0,1] := Finset.mem_singleton.mp hr
    subst r
    exact ⟨by decide,by decide,by simpa [data] using splitChangesRouteValue.1.ge⟩
  · decide

theorem integerPlan : ¬ (model .wholeUnits 2).feasible data plan := by
  intro h
  have bound := (h.1 [0,1] (Finset.mem_singleton_self _)).2.2
  change (1/2 : ℝ) ≤ continuation .wholeUnits data 2 1 at bound
  rw [splitChangesRouteValue.2] at bound
  norm_num at bound

theorem wholeModelsDiffer : ¬ ModelJudge.Equivalent (model .divisible 2) (model .wholeUnits 2) := by
  intro h
  have result := (h.2.2 data plan ((model .divisible 2).value data plan)).mp
    (ModelJudge.attainsOfFeasible _ _ _ data_legal continuousPlan)
  obtain ⟨_,other,hf,hp,_⟩ := result
  change other = plan at hp
  exact integerPlan (hp ▸ hf)

def scoringDependsOnAllocation :
    ConditionalReformulation.Evidence model (model .divisible) := by
  apply ConditionalReformulation.Evidence.depends .divisible .wholeUnits
  · intro n
    exact Reformulation.obligations_iff_equivalent.mpr
      ⟨rfl,fun _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  · intro allSizes
    have eqv := (allSizes 2).equivalent
    exact wholeModelsDiffer
      ⟨eqv.1.symm,fun d => (eqv.2.1 d).symm,fun d x v => (eqv.2.2 d x v).symm⟩

end
end RouteCounterexample
