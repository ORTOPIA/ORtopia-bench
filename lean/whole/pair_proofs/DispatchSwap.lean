import PlanGraph
import Submission
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace DispatchSwap
open WholeReference PlanGraph Classical MeasureTheory
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {p : Parameter} {d : Input p}
abbrev M (p : Parameter) := Fin p.nSpare
abbrev I (p : Parameter) := Fin p.nTrip
def column (x : Plan p) (i : I p) := ∑ m, x.replacement m i
def row (x : Plan p) (m : M p) := ∑ i, x.replacement m i
def amount (d : Input p) (w : p.Shock) (i : I p) :=
  d.routeLength/(2*d.speed) + d.alightTime * d.occupancy w i
def unpaid (d : Input p) (m : M p) := max (d.timeLeft m - (d.period:ℝ)) 0
def road (d : Input p) (m : M p) (i : I p) :=
  d.operationRate / d.speed * d.deadhead (d.sparePosition m) (d.scheduled i)
def retire (d : Input p) (m : M p) (i : I p) (w : p.Shock) :=
  d.operationRate * amount d w i + d.retirementIntegral w m i
def after (d : Input p) (x : Plan p) (w : p.Shock) :=
  d.continuation
    (fun i => (1-column x i)*(d.scheduled i-d.reached w i))
    (fun i => (1-column x i)*d.occupancy w i)
    (fun m => (1-row x m)*unpaid d m + ∑ i, x.replacement m i * amount d w i)
    (fun m => ∑ i, x.replacement m i * d.reached w i)
-- The reference passes the outgoing bus occupancy to the entering bus.
-- The public problem statement assigns zero passengers to a replacement.
-- Preserve every other argument of the published Bellman operator.
def emptyOnReplacement (d : Input p) (x : Plan p) : Input p :=
  { d with continuation := fun gap q t u =>
    d.continuation gap (fun i => (1-column x i)*q i) t u }
-- Candidate states contain cumulative locations instead of signed deviations.
def changeCoordinates (d : Input p) : Input p :=
  { d with continuation := fun loc => d.continuation (fun i => d.scheduled i - loc i) }
theorem inverse (d : Input p) : changeCoordinates (changeCoordinates d) = d := by
  simp [changeCoordinates,sub_sub_cancel]
def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with value := fun d x => (model p).value (emptyOnReplacement d x) x}
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with value := fun d x => (submitted p).value (changeCoordinates d) x}
theorem flag (u a : ℝ) (h : 0 ≤ u) (n : ℕ) :
    (a = 0 ∨ a = 1) ∧ -a < u ∧ u ≤ (u+n)*(1-a) ↔ a = if u ≤ 0 then 1 else 0 := by
  have _hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    rcases h₁ with rfl|rfl
    · rw [if_neg (by linarith)]
    · rw [if_pos (by linarith)]
  · intro ha
    subst a
    split
    · exact ⟨Or.inr rfl,by linarith,by linarith⟩
    · exact ⟨Or.inl rfl,by linarith,by linarith⟩
theorem constraints (ok : (model p).accepts d) (x : Plan p) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨avail,bin,col,rule⟩
    exact ⟨bin,fun m => (flag _ _ (ok.2 m) d.period).mp ⟨avail m,(rule m).2⟩,fun m => (rule m).1,col⟩
  · rintro ⟨bin,avail,bound,col⟩
    have a (m : M p) := (flag _ _ (ok.2 m) d.period).mpr (avail m)
    exact ⟨fun m => (a m).1,bin,col,fun m => ⟨bound m,(a m).2⟩⟩
theorem cardinal {n : ℕ} (f : Fin n → ℝ) (bin : ∀ i, f i = 0 ∨ f i = 1)
    (bound : ∑ i, f i ≤ 1) :
    (∑ i, f i) = 0 ∧ (∀ i, f i = 0) ∨ (∑ i, f i) = 1 := by
  by_cases z : ∀ i, f i = 0
  · exact Or.inl ⟨by simp [z],z⟩
  · obtain ⟨i,hi⟩ := not_forall.mp z
    have nonnegative (j : Fin n) (_h : j ∈ Finset.univ) : 0 ≤ f j := by
      rcases bin j with hj|hj <;> rw [hj]
      norm_num
    have h := Finset.single_le_sum nonnegative (Finset.mem_univ i)
    rw [(bin i).resolve_left hi] at h
    exact Or.inr (le_antisymm bound h)
theorem transition (x : Plan p) (hx : (model p).feasible d x) (w : p.Shock) :
    d.continuation
      (fun i => d.scheduled i - (if column x i = 0 then d.reached w i else d.scheduled i))
      (fun i => if column x i = 0 then d.occupancy w i else 0)
      (fun m => if row x m = 0 then unpaid d m else ∑ i, x.replacement m i * amount d w i)
      (fun m => ∑ i, x.replacement m i * d.reached w i) = after d x w := by
  have c (i : I p) : column x i = 0 ∨ column x i = 1 :=
    (cardinal (fun m => x.replacement m i) (fun m => hx.2.1 m i) (hx.2.2.1 i)).imp_left And.left
  have r (m : M p) : row x m = 0 ∧ (∀ i, x.replacement m i = 0) ∨ row x m = 1 := by
    refine cardinal _ (hx.2.1 m) ((hx.2.2.2 m).1.trans ?_)
    rcases hx.1 m with hm|hm <;> rw [hm]
    norm_num
  unfold after
  congr 1
  · funext i
    rcases c i with hi|hi <;> simp [hi]
  · funext i
    rcases c i with hi|hi <;> simp [hi]
  · funext m
    rcases r m with ⟨hm,hz⟩|hm
    · simp [hm,hz]
    · simp [hm]
def regular (d : Input p) [MeasurableSpace p.Shock] (μ : Measure p.Shock) :=
  (∀ f, d.expectation f = ∫ w, f w ∂μ) ∧
  (∀ i, Integrable (fun w => d.passengerIntegral w i) μ) ∧
  (∀ m i, Integrable (retire d m i) μ) ∧
  (∀ x, (model p).feasible d x → Integrable (after d x) μ)
structure Law (d : Input p) : Prop where
  expectation : ∃ m : MeasurableSpace p.Shock, ∃ μ : @Measure p.Shock m, @regular p d m μ
theorem split (x : Plan p) (hx : (model p).feasible d x) (h : Law d) :
    d.expectation (fun w =>
      ((∑ i, d.passengerIntegral w i) + ∑ m, ∑ i, x.replacement m i * retire d m i w) +
        after d x w) =
    ((∑ i, d.expectation (fun w => d.passengerIntegral w i)) +
      ∑ m, ∑ i, x.replacement m i * d.expectation (retire d m i)) +
        d.expectation (after d x) := by
  obtain ⟨m,μ,repr,pass,exit,next⟩ := h.expectation
  letI : MeasurableSpace p.Shock := m
  have pa (_i : I p) (_ : _i ∈ Finset.univ) := pass _i
  have e (j : M p) (i : I p) (_ : i ∈ Finset.univ) := (exit j i).const_mul (x.replacement j i)
  have rowInt (j : M p) (_ : j ∈ Finset.univ) :
      Integrable (fun w => ∑ i, x.replacement j i * retire d j i w) μ :=
    integrable_finset_sum _ (e j)
  have passInt : Integrable (fun w => ∑ i, d.passengerIntegral w i) μ :=
    integrable_finset_sum _ pa
  have exitInt : Integrable (fun w => ∑ j, ∑ i, x.replacement j i * retire d j i w) μ :=
    integrable_finset_sum _ rowInt
  have both : Integrable (fun w => (∑ i, d.passengerIntegral w i) +
      ∑ j, ∑ i, x.replacement j i * retire d j i w) μ := passInt.add exitInt
  simp only [repr]
  rw [integral_add both (next x hx),integral_add passInt exitInt,
      integral_finset_sum _ pa,integral_finset_sum _ rowInt]
  have factor (j : M p) (i : I p) :
      (∫ w, x.replacement j i * retire d j i w ∂μ) =
        x.replacement j i * ∫ w, retire d j i w ∂μ := by
    simpa only [smul_eq_mul] using (integral_smul (x.replacement j i) (retire d j i) (μ := μ))
  simp only [integral_finset_sum _ (e _),factor]
theorem objective (x : Plan p) (hx : (model p).feasible d x) (h : Law d) :
    (refGraph p).value d x = (candGraph p).value d x := by
  have start : (candGraph p).value d x =
      (∑ m, ∑ i, x.replacement m i * road d m i) +
      d.expectation (fun w =>
        ((∑ i, d.passengerIntegral w i) + ∑ m, ∑ i, x.replacement m i * retire d m i w) +
          after d x w) := by
    apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun i _ => ?_))
      dsimp only [changeCoordinates,road]
      ring
    · apply congrArg d.expectation
      funext w
      exact congrArg (fun c => ((∑ i, d.passengerIntegral w i) +
        ∑ m, ∑ i, x.replacement m i * retire d m i w) + c) (transition x hx w)
  rw [start,split x hx h]
  change (∑ i, (d.expectation (fun w => d.passengerIntegral w i) +
      ∑ m, x.replacement m i * (road d m i + d.expectation (retire d m i)))) +
       d.expectation (after d x) = _
  simp only [mul_add,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := @Finset.univ (I p) _) (t := @Finset.univ (M p) _)]
  rw [Finset.sum_comm (s := @Finset.univ (I p) _) (t := @Finset.univ (M p) _)]
  ring
theorem full (d : Input p) (ok : (model p).accepts d) (h : Law d) (y : Plan p) (v : Value p) :
    Reachable (refGraph p) d y v ↔ Reachable (candGraph p) d y v := by
  constructor
  · rintro ⟨x,hx,hy,hv⟩
    exact ⟨x,(constraints ok x).mp hx,hy,(objective x hx h).symm.trans hv⟩
  · rintro ⟨x,hx,hy,hv⟩
    have hr := (constraints ok x).mpr hx
    exact ⟨x,hr,hy,(objective x hr h).trans hv⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨1,1,Unit⟩
  let data : Input q := ⟨1,2,1,0,0,fun _ => 0,fun _ => 0,fun _ => 0,fun _ _ => 0,
    fun _ _ => 1,fun _ _ => 0,fun _ _ _ => 0,fun _ _ => 0,fun f => f (),fun _ a _ _ => a 0⟩
  let x : Plan q := ⟨fun _ _ => 1,fun _ => 1⟩
  refine PlanGraph.refOnly (a := model q) (b := submitted q) data x ?_ ?_ ?_ (h q)
  · norm_num [model,data,q]
  · dsimp only [model,data,q,x]
    norm_num
  · rintro ⟨z,_,hp,hv⟩
    change z = x at hp
    subst z
    dsimp only [submitted,model,data,q,x] at hv
    norm_num at hv
end
end DispatchSwap
#print axioms DispatchSwap.inverse
#print axioms DispatchSwap.flag
#print axioms DispatchSwap.constraints
#print axioms DispatchSwap.cardinal
#print axioms DispatchSwap.transition
#print axioms DispatchSwap.split
#print axioms DispatchSwap.objective
#print axioms DispatchSwap.full
#print axioms DispatchSwap.separation
