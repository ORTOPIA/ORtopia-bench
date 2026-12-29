import Submission
import WholeReference
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

open WholeReference

noncomputable section

private abbrev p0208Param : Parameter :=
  ⟨1, 0, 0, fun _ _ _ => 0⟩

-- One tank, no links. The original only fixes volume at date 0, outside its index set 1..2.
private def p0208Data : Input p0208Param where
  node := fun _ => .tank
  link := fun _ => .valve
  source := fun _ => (0 : Fin 1)
  dest := fun _ => (0 : Fin 1)
  loHead := fun _ _ => 0
  hiHead := fun _ _ => 1
  prescribed := fun _ _ => 0
  bottom := fun _ _ => 0
  demand := fun _ _ => 0
  minTankFlow := fun _ _ => 0
  maxTankFlow := fun _ _ => 0
  diameter := fun _ => 2
  initialVolume := fun _ => 0
  low := fun _ _ => 0
  high := fun _ _ => 0
  dirLow := fun _ _ _ => 0
  length := fun _ => 1
  resistance := fun _ => 0
  pumpA := fun _ => 0
  pumpB := fun _ => 0
  pumpC := fun _ => 0
  rate := fun _ _ => 0
  fee := fun _ _ => 0
  maxStarts := fun _ => 0
  minOn := 0
  minOff := 0
  stamp := fun _ => 0
  duration := fun _ => 1
  point := fun _ _ _ _ => 0


def myPlan : Plan p0208Param :=
  ⟨fun _ _ => 1, fun _ _ => 0, fun _ _ => false⟩
def myRaw : (submitted p0208Param).Raw p0208Data :=
  ⟨myPlan, fun e => Fin.elim0 e⟩

open Classical
open scoped BigOperators
def sourceDomain (p : GParam) (d : GInput p) : Prop :=
  (((((WholeReference.Parameter.extraPeriods p) + (1)) ≥ (1)) ∧ (∀ v9 : (Fin (WholeReference.Parameter.links p)), ((((WholeReference.Input.source d) v9) ≠ ((WholeReference.Input.dest d) v9)) ∧ (∀ v23 : (Fin (WholeReference.Parameter.links p)), (((((WholeReference.Input.source d) v9) = ((WholeReference.Input.source d) v23)) ∧ (((WholeReference.Input.dest d) v9) = ((WholeReference.Input.dest d) v23))) → (v9 = v23)))))) ∧ (∀ v50 : (Fin (WholeReference.Parameter.nodes p)), ((∀ v55 : (Fin ((WholeReference.Parameter.extraPeriods p) + (2))), ((((WholeReference.Input.loHead d) v50 v55) ≤ ((WholeReference.Input.hiHead d) v50 v55)) ∧ ((((WholeReference.Input.node d) v50) = (WholeReference.NodeKind.tank)) → (((WholeReference.Input.bottom d) v50 v55) ≤ ((WholeReference.Input.loHead d) v50 v55))))) ∧ ((((WholeReference.Input.node d) v50) = (WholeReference.NodeKind.tank)) → ((((WholeReference.Input.diameter d) v50) > (0)) ∧ (((WholeReference.Input.initialVolume d) v50) ≥ (0)) ∧ (∀ v111 : (Fin ((WholeReference.Parameter.extraPeriods p) + (1))), (((WholeReference.Input.minTankFlow d) v50 v111) ≤ ((WholeReference.Input.maxTankFlow d) v50 v111))))))) ∧ (∀ v128 : (Fin ((WholeReference.Parameter.extraPeriods p) + (1))), ((((WholeReference.Input.duration d) v128) > (0)) ∧ (((WholeReference.Input.stamp d) v128) ≥ (0)) ∧ (∀ v147 : (Fin ((WholeReference.Parameter.extraPeriods p) + (1))), (((Fin.val v128) < (Fin.val v147)) → (((WholeReference.Input.stamp d) v128) < ((WholeReference.Input.stamp d) v147)))))) ∧ (∀ v168 : (Fin (WholeReference.Parameter.links p)), (∀ v172 : (Fin ((WholeReference.Parameter.extraPeriods p) + (1))), ((((WholeReference.Input.dirLow d) v168 v172 (true)) ≥ (0)) ∧ (((WholeReference.Input.dirLow d) v168 v172 (false)) ≥ (0)) ∧ ((¬ (((WholeReference.Input.link d) v168) = (WholeReference.LinkKind.pump))) → (((WholeReference.Input.low d) v168 v172) ≤ ((WholeReference.Input.high d) v168 v172))) ∧ ((((WholeReference.Input.link d) v168) = (WholeReference.LinkKind.pump)) → (((WholeReference.Input.low d) v168 v172) > (0)))))) ∧ (∀ v228 : (Fin (WholeReference.Parameter.links p)), (((((WholeReference.Input.link d) v228) = (WholeReference.LinkKind.pipe)) → ((((WholeReference.Input.length d) v228) > (0)) ∧ (((WholeReference.Input.resistance d) v228) > (0)))) ∧ ((((WholeReference.Input.link d) v228) = (WholeReference.LinkKind.pump)) → ((((WholeReference.Input.pumpA d) v228) > (0)) ∧ (((WholeReference.Input.pumpB d) v228) < (0)) ∧ (((WholeReference.Input.pumpC d) v228) > (1)))))) ∧ (∀ v279 : (Fin (WholeReference.Parameter.links p)), (∀ v283 : (Fin ((WholeReference.Parameter.extraPeriods p) + (1))), (∀ v289 : (Bool), (((((WholeReference.Input.link d) v279) = (WholeReference.LinkKind.pipe)) ∨ ((((WholeReference.Input.link d) v279) = (WholeReference.LinkKind.pump)) ∧ (v289 = (true)))) → (∀ v309 : (Fin (((WholeReference.Parameter.extraPoints p) v279 v283 v289) + (2))), ((((WholeReference.Input.point d) v279 v283 v289 v309) ≥ (0)) ∧ (∀ v329 : (Fin (((WholeReference.Parameter.extraPoints p) v279 v283 v289) + (2))), (((Fin.val v329) = (Nat.succ (Fin.val v309))) → (((WholeReference.Input.point d) v279 v283 v289 v309) ≤ ((WholeReference.Input.point d) v279 v283 v289 v329)))))))))) ∧ ((fun v362 : ((Fin (WholeReference.Parameter.links p)) → (ℝ)) => (fun v368 : ((Fin (WholeReference.Parameter.links p)) → (ℝ)) => (∀ v374 : (Fin (WholeReference.Parameter.links p)), ((((WholeReference.Input.link d) v374) = (WholeReference.LinkKind.pump)) → (((v362 v374) ≥ (0)) ∧ ((v368 v374) ≥ (0))))))) (fun v396 : (Fin (WholeReference.Parameter.links p)) => (WholeReference.Input.minOn d)) (fun v402 : (Fin (WholeReference.Parameter.links p)) => (WholeReference.Input.minOff d))))

theorem actualInput : sourceDomain p0208Param p0208Data := by
  norm_num [sourceDomain,p0208Param,p0208Data]

#print axioms actualInput
theorem qBound : 2 / 3 ≤ quarterPi := by
  let f (k : ℕ) := (1:ℝ)/(4*k+1)-1/(4*k+3)
  let a (n : ℕ) := ∑ k ∈ Finset.range n, f k
  have hi (n : ℕ) : a n ≤ 1 - 1 / (4 * (n:ℝ) + 1) := by
    induction n with
    | zero => norm_num [a]
    | succ n ih =>
      have step : a (n+1) = a n + f n := by simp [a,Finset.sum_range_succ]
      have less : (1:ℝ) / (4 * ((n+1:ℕ):ℝ) + 1) ≤ 1 / (4 * (n:ℝ) + 3) := by
        apply one_div_le_one_div_of_le
        · positivity
        · push_cast; linarith
      rw [step]
      dsimp only [f]
      linarith
  have bd : BddAbove (Set.range a) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact (hi n).trans (sub_le_self _ (by positivity))
  have h1 : (2:ℝ)/3 = a 1 := by norm_num [a,f]
  rw [h1]
  exact le_csSup bd (Set.mem_range_self 1)

theorem ok : (model p0208Param).accepts p0208Data := by
  refine ⟨fun e => Fin.elim0 e, fun e => Fin.elim0 e, ?_⟩
  intro i t _
  exact le_rfl

theorem valid : (submitted p0208Param).feasible p0208Data myRaw := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i t
    simp [myRaw,myPlan,p0208Data]
  · intro i t
    simp [myRaw,myPlan,p0208Data,p0208Param]
  · intro i hi
    simp [myRaw,myPlan,p0208Data,p0208Param]
    positivity
  · simp [p0208Param,myPlan,myRaw,p0208Data]

theorem noRef (v : ℝ) : ¬PlanGraph.Reachable (model p0208Param) p0208Data myPlan v := by
  rintro ⟨x, hx, hplan, _⟩
  have hvol := (((hx.1 (0:Fin 1)).2.1) rfl).1
  change x.toPlan = myPlan at hplan
  rw [hplan] at hvol
  norm_num [volume, myPlan, p0208Data] at hvol
  linarith [qBound]
end

theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro hh
  exact noRef _ (((hh p0208Param).2 p0208Data ok myPlan ((submitted p0208Param).value p0208Data myRaw)).mpr
    ⟨myRaw, valid, rfl, rfl⟩)
#print axioms verified