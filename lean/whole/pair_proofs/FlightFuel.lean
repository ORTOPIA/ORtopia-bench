import Submission
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace FlightFuel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4800
variable {p : Parameter} (d : Input p) (x : Plan p)
abbrev Aux (p : Parameter) := Flight p → (Fleet p → ℝ) × ℝ × ℝ × ℝ
def Law := ∀ l f, 0 < d.originalSpeed l f
def inv (i : Flight p) (k : Fleet p) := if x.assigned i = k then (x.speed i k)⁻¹ else 0
def gap (i : Flight p) := d.departure i - d.arrival i + (∑ k, (x.delay i k + x.cruise i k)) +
   ∑ k, d.nonCruise i k * flag x i k
def usage (i : Flight p) := ∑ k, fuel d i k (x.speed i k) (inv x i k)
def base (i : Flight p) :=
  let k := d.original i
  let u := d.originalSpeed i k
  d.distance i * (d.squareCoef i k*u^2 + d.linearCoef i k*u +
    d.reciprocalSquareCoef i k/u^2 + d.reciprocalCubeCoef i k/u^3)
def encode : Aux p := fun i => (inv x i, gap d x i, arrivalDelay d x i, usage d x i)
def clear : Plan p := { x with swap := fun i j => if j ∈ d.partners i then x.swap i j else false }

theorem billed (i : Flight p) : max 0 (gap d x i) = arrivalDelay d x i := by
  simp only [gap,arrivalDelay,Finset.sum_add_distrib,add_assoc]
theorem comp (a b : ℝ) : (a ≤ b ∧ 0 ≤ b ∧ b*(b-a)=0) ↔ b = max 0 a := by
  constructor
  · rintro ⟨h,j,k⟩
    rcases mul_eq_zero.mp k with r|r
    · rw [r] at h ⊢
      exact (max_eq_left h).symm
    · rw [sub_eq_zero.mp r] at j ⊢
      exact (max_eq_right j).symm
  · rintro rfl
    refine ⟨le_max_right _ _,le_max_left _ _,?_⟩
    rcases le_total 0 a with h|h
    · simp [max_eq_right h]
    · simp [max_eq_left h]
theorem seating (i : Flight p) : (∑ k, d.seats k * flag x i k) = d.seats (x.assigned i) := by
  simp [flag,mul_ite]
theorem inverse (i : Flight p) (k : Fleet p) (b : ℝ)
    (e : x.speed i k * b = flag x i k) (z : 0 ≤ b)
    (u : b ≤ flag x i k / d.originalSpeed i k) : b = inv x i k := by
  by_cases h : x.assigned i = k
  · simp [flag,h] at e
    simp only [inv,if_pos h]
    exact (inv_eq_of_mul_eq_one_right e).symm
  · simp [flag,h] at u
    simpa [inv,h] using le_antisymm u z
theorem energy (i : Flight p) : usage d x i =
    d.distance i * ∑ k, (d.squareCoef i k * x.speed i k ^ 2 + d.linearCoef i k * x.speed i k +
       d.reciprocalSquareCoef i k * inv x i k ^ 2 + d.reciprocalCubeCoef i k * (inv x i k ^ 2 * inv x i k)) := by
  simp only [usage,fuel,Finset.mul_sum,show (3:ℕ)=2+1 by decide,pow_succ]
theorem net : (∑ i, usage d x i) - (∑ i, base d i) = incrementalFuel d x := by
  simp only [incrementalFuel,base,usage,inv,fuel,div_eq_mul_inv,inv_pow]
theorem cost : (submitted p).value d (x,encode d x) = (model p).value d x := by
  change (∑ i, d.delayCost i * arrivalDelay d x i) +
    (d.fuelPrice + d.carbonPrice*d.conversion) * ((∑ i, usage d x i) - (∑ i,base d i)) +
    (∑ i, ∑ j ∈ d.partners i, d.swapCost i j * (if x.swap i j then 1 else 0)) +
    (∑ i, d.spillCost i * x.passengerAdjustment i) = _
  rw [net]
  simp only [model,mul_ite,mul_one,mul_zero]
theorem restore (a : Aux p) (h : (submitted p).feasible d (x,a)) : a = encode d x := by
  obtain ⟨_,_,_,_,_,_,hg,hl,_,hr,_,hf,_⟩ := h
  have eq (i : Flight p) (k : Fleet p) : (a i).1 k = inv x i k :=
    inverse d x i k _ (hr i k).2.1 (hr i k).1 (hr i k).2.2
  funext i
  have g : (a i).2.1 = gap d x i := hg i
  have l : (a i).2.2.1 = max 0 (a i).2.1 := (comp _ _).mp (hl i)
  rw [g,billed] at l
  refine Prod.ext (funext (eq i)) (Prod.ext g (Prod.ext l ?_))
  change (a i).2.2.2 = usage d x i
  rw [energy,show inv x i = (a i).1 from (funext (eq i)).symm]
  exact hf i

theorem readyCalc (i : Flight p) (k : Fleet p) :
    (d.departure i+d.turnaround i)*flag x i k + x.delay i k + x.cruise i k +
     d.nonCruise i k*flag x i k = ready d x i k := by unfold ready; ring
theorem flags (i : Flight p) (k : Fleet p) (b : Bool) :
    (if b then (1:ℝ) else 0) ≤ flag x i k ↔ (b = true → x.assigned i = k) := by
  cases b <;> by_cases e : x.assigned i = k <;> simp [flag,e]
theorem reciprocal (i : Flight p) (k : Fleet p) (v : Law d)
    (lo : d.originalSpeed i k * flag x i k ≤ x.speed i k) :
    0 ≤ inv x i k ∧ x.speed i k * inv x i k = flag x i k ∧
    inv x i k ≤ flag x i k / d.originalSpeed i k := by
  by_cases e : x.assigned i = k
  · simp only [flag, if_pos e, mul_one] at lo
    have z := lt_of_lt_of_le (v i k) lo
    simp only [inv, flag, if_pos e,one_div]
    exact ⟨inv_nonneg.mpr z.le,mul_inv_cancel z.ne',by simpa only [one_div] using one_div_le_one_div_of_le (v i k) lo⟩
  · simp [inv,flag,e]
theorem forward (v : Law d) (h : feasible d x) :
    (submitted p).feasible d (x,encode d x) := by
  obtain ⟨hs,hc,h1,h2,hp,ha,hcng,hw⟩ := h
  refine ⟨?_,?_,fun i => (hp i).2,?_,?_,?_,fun _ => rfl,?_,?_,?_,?_,energy d x,?_,
    fun i => (hp i).1,fun i => (ha i).1,fun i j _ => (hw i j).1,?_,?_,?_,?_⟩
  · intro i
    cases d.prescribed i <;> simp
  · intro i
    simp
  · exact fun i k => ⟨(hs i k).2.1,(hs i k).2.2.2.2.2.1⟩
  · exact fun i k => ⟨(hs i k).1,(hs i k).2.2.2.2.2.2⟩
  · exact fun i k => ⟨(hs i k).2.2.1,(hs i k).2.2.2.2.1⟩
  · exact fun i => (comp _ _).mpr (billed d x i).symm
  · intro i
    have a := (ha i).2
    rw [← seating d x i] at a
    exact a
  · exact fun i k => reciprocal d x i k v (hs i k).2.2.2.2.2.2.1
  · exact fun i k => ⟨sq_nonneg _,sq_nonneg _,mul_nonneg (sq_nonneg _)
      (reciprocal d x i k v (hs i k).2.2.2.2.2.2.1).1⟩
  · rw [← net d x] at hc
    exact hc
  · intro i
    dsimp only
    intro k
    have t := abs_le.mp (hcng i k)
    exact ⟨t.2,by
      change flag x i k - flag x (d.successor i) k ≤ swaps d x i
      linarith only [t.1]⟩
  · intro i j _
    exact ⟨(flags x _ _ _).mpr (fun b => ((hw i j).2 b).2.1),
           (flags x _ _ _).mpr (fun b => ((hw i j).2 b).2.2)⟩
  · intro i j h
    have t := h1 i j h
    dsimp only at t
    rw [← readyCalc] at t
    exact t
  · intro i k h
    have t := h2 i k h
    rw [← readyCalc] at t
    exact t

theorem sameCount (i : Flight p) : swaps d (clear d x) i = swaps d x i := by
  apply Finset.sum_congr rfl
  intro j hj
  simp [clear,hj]
theorem sameCost : (model p).value d (clear d x) = (model p).value d x := by
  have h (i : Flight p) :
      (∑ j ∈ d.partners i, if (clear d x).swap i j then d.swapCost i j else 0) =
      ∑ j ∈ d.partners i, if x.swap i j then d.swapCost i j else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [clear,hj]
  simp only [model,h]
  rfl

theorem backward (v : Law d) (ok : (model p).accepts d)
    (h : (submitted p).feasible d (x,encode d x)) :
    feasible d (clear d x) := by
  obtain ⟨_,_,hf,hd,hs,ht,_,_,ha,_,_,_,hc,hp,ho,hw,hcng,hnew,h1,h2⟩ := h
  have c : d.conversion * ((∑ i,usage d x i) - ∑ i,base d i) ≤ d.carbonLimit := hc
  rw [net] at c
  refine ⟨?_,c,?_,?_,?_,?_,?_,?_⟩
  · intro i k
    refine ⟨(hs i k).1,(hd i k).1,(ht i k).1,?_,(ht i k).2, (hd i k).2,(hs i k).2⟩
    intro e
    have lo : d.originalSpeed i k * flag x i k ≤ x.speed i k := (hs i k).2.1
    change x.assigned i = k at e
    rw [flag,if_pos e,mul_one] at lo
    exact lt_of_lt_of_le (v i k) lo
  · intro i j hj
    dsimp only
    rw [← readyCalc]
    exact h1 i j hj
  · intro i k hk
    rw [← readyCalc]
    exact h2 i k hk
  · intro k
    refine ⟨?_,hf k⟩
    simp only [sameCount]
    exact hp k
  · intro i
    rw [sameCount]
    have a : 0 ≤ x.passengerAdjustment i ∧ x.passengerAdjustment i ≤
        d.passengers i - ∑ k, d.seats k * flag x i k := ha i
    rw [seating] at a
    exact ⟨ho i,a⟩
  · intro i k
    rw [sameCount]
    have t : flag x (d.successor i) k - flag x i k ≤ swaps d x i ∧
        flag x i k - flag x (d.successor i) k ≤ swaps d x i := hcng i k
    apply abs_le.mpr
    exact ⟨by change -swaps d x i ≤ flag x (d.successor i) k - flag x i k
              linarith only [t.2],t.1⟩
  · intro i j
    by_cases hj : j ∈ d.partners i
    · have hi := ok.2.1 i j hj
      change (if j ∈ d.partners i then x.swap i j else false) =
        (if i ∈ d.partners j then x.swap j i else false) ∧ _
      rw [if_pos hj,if_pos hi]
      refine ⟨hw i j hj,fun b => ⟨hj,?_,?_⟩⟩
      · exact (flags x _ _ _).mp (hnew i j hj).1 (by simpa [clear,hj] using b)
      · exact (flags x _ _ _).mp (hnew i j hj).2 (by simpa [clear,hj] using b)
    · have hi : i ∉ d.partners j := fun h => hj (ok.2.1 j i h)
      simp [clear,hj,hi]

theorem fixed (h : feasible d x) : clear d x = x := by
  have e : (fun i j => if j ∈ d.partners i then x.swap i j else false) = x.swap := by
    funext i j
    by_cases hj : j ∈ d.partners i
    · simp [hj]
    · have a := h.2.2.2.2.2.2.2 i j
      have z : x.swap i j ≠ true := fun b => hj (a.2 b).1
      simp [hj,z]
  unfold clear
  rw [e]
abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  { submitted p with observe := fun d a => clear d ((submitted p).observe d a) }
theorem full (ok : (model p).accepts d) (v : Law d) (y : Plan p) (b : Value p) :
    Reachable (refGraph p) d y b ↔ Reachable (candGraph p) d y b := by
  constructor
  · rintro ⟨u,hu,e,j⟩
    exact ⟨(u,encode d u),forward d u v hu,(fixed d u hu).trans e,(cost d u).trans j⟩
  · rintro ⟨⟨u,a⟩,hu,e,j⟩
    have t := restore d u a hu
    subst a
    exact ⟨clear d u,backward d u v ok hu,e,(sameCost d u).trans ((cost d u).symm.trans j)⟩
abbrev q : Parameter := ⟨1,1,0⟩
def exampleD : Input q := {
  partners := fun _ => ∅
  path := fun _ => ∅
  first := fun _ => 0
  successor := id
  original := fun _ => 0
  prescribed := fun _ => none
  departure := 0
  arrival := 0
  turnaround := 0
  distance := 0
  maxDelay := 0
  delayCost := 0
  passengers := 0
  spillCost := 0
  nonCruise := 0
  originalSpeed := 1
  upperSpeed := 1
  squareCoef := 0
  linearCoef := 0
  reciprocalSquareCoef := 0
  reciprocalCubeCoef := 0
  swapCost := 0
  seats := 0
  fuelPrice := 1
  carbonPrice := 0
  conversion := 1
  carbonLimit := 0 }
def exampleX : Plan q := ⟨fun _ => 0, fun _ _ => true, 0, 1, 0, 0⟩
theorem trial : (submitted q).feasible exampleD (exampleX,encode exampleD exampleX) := by
  unfold submitted
  dsimp only
  norm_num [exampleD,exampleX,encode,gap,inv,usage,flag,arrivalDelay,fuel,q,
    Fleet,Flight,Fin.sum_univ_one,Fin.forall_fin_succ]
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro same
  have ok : (model q).accepts exampleD := by
    simp [model,q,exampleD,Flight]
  obtain ⟨w,h,e,_⟩ := ((same q).2 exampleD ok exampleX
      ((submitted q).value exampleD (exampleX,encode exampleD exampleX))).mpr
      ⟨_,trial,rfl,rfl⟩
  change w = exampleX at e
  subst w
  have bad := ((h.2.2.2.2.2.2.2 0 0).2 rfl).1
  exact Finset.not_mem_empty _ bad
end
end FlightFuel
#print axioms FlightFuel.inverse
#print axioms FlightFuel.billed
#print axioms FlightFuel.energy
#print axioms FlightFuel.restore
#print axioms FlightFuel.forward
#print axioms FlightFuel.backward
#print axioms FlightFuel.fixed
#print axioms FlightFuel.sameCost
#print axioms FlightFuel.cost
#print axioms FlightFuel.full
#print axioms FlightFuel.trial
#print axioms FlightFuel.separation
