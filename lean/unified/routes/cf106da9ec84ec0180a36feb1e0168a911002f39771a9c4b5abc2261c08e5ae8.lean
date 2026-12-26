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
variable {p : GParam}
abbrev Bundle (p : GParam) := Fin p.bands → ℝ × Bool
abbrev Extra (p : GParam) :=
  (Depot p → TypeId p → Trip p → Bool → Bundle p) ×
  (Depot p → TypeId p → Link p → Bool → Bundle p)
def readBand (f : Bundle p) : BandUse p := ⟨fun h => (f h).1,fun h => (f h).2⟩
def writeBand (z : BandUse p) : Bundle p := fun h => (z.amount h,z.enabled h)
def encode (x : Decision p) : GPlan p × Extra p :=
  (fun w k => (x w k).toOperations,
    (fun w k i active => writeBand (if active then (x w k).serviceBand i else (x w k).startBand i)),
    fun w k a dead => writeBand (if dead then (x w k).deadBand a else (x w k).chargeBand a))
def decode (x : GPlan p × Extra p) : Decision p := fun w k =>
  ⟨x.1 w k,fun i => readBand (x.2.1 w k i true),fun i => readBand (x.2.1 w k i false),
    fun a => readBand (x.2.2 w k a false),fun a => readBand (x.2.2 w k a true)⟩
theorem leftInv (x : Decision p) : decode (encode x) = x := rfl
theorem gate {a u : Bool} : bit a ≤ bit u ↔ (a=true → u=true) := by
  cases a <;> cases u <;> norm_num [bit]
theorem band (d : GInput p) (z : Bundle p) (q u l : ℝ) (a : Bool) :
    bandOk d (readBand z) q u l a ↔
    (∑ h, (z h).1) = q ∧ ∀ h, (z h).1 ≥ 0 ∧
      (z h).1 ≤ (d.upper h - d.lower h) * bit (z h).2 ∧
      bit (z h).2 ≤ bit a ∧ (z h).1 ≤ u - d.lower h + 1 - bit (z h).2 ∧
      (z h).1 ≤ d.upper h - l + 1 - bit (z h).2 := by
  dsimp only [bandOk,readBand]
  refine and_congr Iff.rfl ?_
  apply forall_congr'
  intro h
  rw [gate]
  tauto

theorem noFreeCharge {t q a r m : ℝ} (hr : 0 < r) (lo : 0 ≤ q) (eq : q = r*t)
    (up : q ≤ m*a) (z : a = 0) : t = 0 := by
  rw [z,mul_zero] at up
  exact (mul_eq_zero.mp (eq.symm.trans (le_antisymm up lo))).resolve_left hr.ne'

theorem covered (x : Decision p) (i : Trip p) (one : (∑ w,∑ k,incoming (x w k) i) = 1)
    (w : Depot p) (k : TypeId p) : incoming (x w k) i ≤ 1 := by
  have nn (u : Bool) : 0 ≤ bit u := by cases u <;> norm_num [bit]
  have bound (a : Depot p) (l : TypeId p) : 0 ≤ incoming (x a l) i := by
    refine add_nonneg (nn _) (Finset.sum_nonneg ?_)
    intro z _
    split
    · exact nn _
    · exact le_rfl
  rw [← one]
  exact (Finset.single_le_sum (fun l _ => bound w l) (Finset.mem_univ k)).trans
    (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun l _ => bound a l)) (Finset.mem_univ w))

theorem same (d : GInput p) (hd : (gold p).accepts d) (z : GPlan p × Extra p) :
    (gold p).feasible d (decode z) ↔ (submitted p).feasible d z := by
  dsimp only [gold,model,feasible,submitted]
  let x := decode z
  have eqBit (u : Bool) : (if u then (1:ℝ) else 0) = 0 ↔ u = false := by
    cases u <;> norm_num
  constructor
  · rintro ⟨one,run⟩
    have ops w k i := (run w k).2.2.1 i
    have link w k a := (run w k).2.2.2 a
    refine ⟨fun w k => ⟨(run w k).1,(run w k).2.1⟩,
      fun w k i => ⟨(ops w k i).2.2.2.2.1.symm,covered x i (one i) w k⟩,one,
      fun w k a h => (eqBit _).mpr ((link w k a).1 h),?_,?_,fun w k i => (ops w k i).2.2.2.2.2.2.1,
      fun w k a => (link w k a).2.1,?_,fun w k a => (link w k a).2.2.2.2.2.2.1,
      fun w k a => (link w k a).2.2.2.2.2.2.2.1,?_,?_,?_,?_,?_⟩
    · intro w k i
      obtain ⟨a,b,c,e,_⟩ := ops w k i
      exact ⟨a,b,c,e⟩
    · intro w k i
      obtain ⟨_,_,_,_,flow,energy,_⟩ := ops w k i
      exact energy.trans (congrArg (_ * ·) flow.symm)
    · intro w k a
      obtain ⟨_,_,t,q,r,u,_⟩ := link w k a
      exact ⟨t,q,r,u,noFreeCharge hd.1 q r u⟩
    · intro w k a
      obtain ⟨_,_,_,_,_,_,_,_,lo,hi,bill,_⟩ := link w k a
      exact ⟨lo,bill,hi⟩
    · intro w k i
      exact (band d _ _ _ _ ((z.1 w k).first i)).mp (ops w k i).2.2.2.2.2.2.2.2
    · intro w k i
      exact (band d _ _ _ _ true).mp (ops w k i).2.2.2.2.2.2.2.1
    · intro w k a
      exact (band d _ _ _ _ ((z.1 w k).follow a)).mp (link w k a).2.2.2.2.2.2.2.2.2.2.2.1
    · intro w k a
      exact (band d _ _ _ _ ((z.1 w k).follow a)).mp (link w k a).2.2.2.2.2.2.2.2.2.2.2.2
  · rintro ⟨fleet,flow,one,forbid,bounds,energy,first,time,charge,pre,post,bill,startBand,
      serviceBand,chargeBand,deadBand⟩
    refine ⟨one,fun w k => ⟨(fleet w k).1,(fleet w k).2,?_,?_⟩⟩
    · intro i
      obtain ⟨a,b,c,e⟩ := bounds w k i
      have eq : incoming (x w k) i = outgoing (x w k) i := (flow w k i).1.symm
      exact ⟨a,b,c,e,eq,(energy w k i).trans (congrArg (d.tripEnergy k i * ·) eq),first w k i,
        (band d _ _ _ _ true).mpr (serviceBand w k i),
        (band d _ _ _ _ ((z.1 w k).first i)).mpr (startBand w k i)⟩
    · intro a
      obtain ⟨t,q,r,u,_⟩ := charge w k a
      obtain ⟨lo,f,hi⟩ := bill w k a
      exact ⟨fun h => (eqBit _).mp (forbid w k a h),time w k a,t,q,r,u,pre w k a,post w k a,
        lo,hi,f,(band d _ _ _ _ ((z.1 w k).follow a)).mpr (chargeBand w k a),
        (band d _ _ _ _ ((z.1 w k).follow a)).mpr (deadBand w k a)⟩

theorem cost (d : GInput p) (z : GPlan p × Extra p) :
    (gold p).value d (decode z) = (submitted p).value d z := by
  dsimp only [gold,model,submitted]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro a _
  rw [add_right_comm]
  rfl

theorem fullClaim (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    exact ⟨encode x,(same d hd _).mp h,rfl,(cost d (encode x)).symm⟩
  · intro d hd z h
    exact ⟨decode z,(same d hd _).mpr h,rfl,cost d z⟩
end
#print axioms leftInv
#print axioms same
#print axioms cost
#print axioms fullClaim



#check fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := fullClaim
#print axioms R13exact
#check R13exact
#check leftInv
#check same
#check cost
#check fullClaim
