import Submission
import WholeReference
import PlanGraph

set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

open WholeReference

noncomputable section

private abbrev p0208Param : Parameter :=
  ⟨1, 1, 0, fun _ _ _ => 0⟩

-- One tank has a self-loop valve with zero flow and equal heads at both dates.
private def p0208Data : Input p0208Param where
  node := fun _ => .tank
  link := fun _ => .valve
  source := fun _ => (0 : Fin 1)
  dest := fun _ => (0 : Fin 1)
  loHead := fun _ _ => 0
  hiHead := fun _ _ => 0
  prescribed := fun _ _ => 0
  bottom := fun _ _ => 0
  demand := fun _ _ => 0
  minTankFlow := fun _ _ => 0
  maxTankFlow := fun _ _ => 0
  diameter := fun _ => 1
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

private def p0208Decision : Decision p0208Param where
  toPlan := {
    head := fun _ _ => 0
    flow := fun _ _ => 0
    running := fun _ _ => true
  }
  direction := fun _ _ => false
  start := fun _ _ => false
  stop := fun _ _ => false
  drop := fun _ _ _ => 0
  gain := fun _ _ => 0
  part := fun _ _ _ _ => 0
  segment := fun _ _ _ _ => false

private theorem p0208Accepted :
    (WholeReference.model p0208Param).accepts p0208Data := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    simp [p0208Data]
  · intro e t s
    simp [p0208Data]
  · intro i t
    simp [p0208Data]

private theorem p0208Feasible :
    (WholeReference.model p0208Param).feasible p0208Data p0208Decision := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    simp [nodesOK, box, volume, nodeFlow, p0208Data, p0208Decision]
  · intro e t
    simp [localArc, box, dirFlow, dirFlag, bit, p0208Data, p0208Decision]
  · intro e
    simp [p0208Data]
  · intro e t s
    simp [p0208Data]

end

-- The reference permits this open valve, while every submitted lift forces its public running flag to false.
theorem verified : ¬ (∀ p : _root_.WholeReference.Parameter, _root_.PlanGraph.Equivalent (_root_.WholeReference.model p) (_root_.submitted p)) := by
  intro h
  refine PlanGraph.refOnly
    (a := WholeReference.model p0208Param) (b := submitted p0208Param)
    p0208Data p0208Decision p0208Accepted p0208Feasible ?_ (h p0208Param)
  rintro ⟨y, hy, hplan, _⟩
  let e : Link p0208Param := (0 : Fin 1)
  let t : Time p0208Param := (0 : Fin 1)
  have hcurves := hy.2.2.2.2.2.2.2
  have htiming := hcurves.2.2.2
  have hcuts := htiming.2.2.2.2
  have hflags := hcuts.2.2.2
  have hnonpump : p0208Data.link e ≠ LinkKind.pump := by
    simp [p0208Data]
  have hoff := ((hflags e t).2.1 hnonpump).1
  have hrun := congrArg (fun z : Plan p0208Param => z.running e t) hplan
  have hbad : true = false := hrun.symm.trans hoff
  cases hbad

#print axioms verified
