import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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
open private WholeReference.bit WholeReference.trucksUsing WholeReference.mountedCount WholeReference.launchCount WholeReference.arrivals from WholeReference
open scoped BigOperators
variable {p : GParam}
abbrev b := WholeReference.bit
theorem bz (a : Bool) : (if a then (1:ℝ) else 0) = 0 ↔ a = false := by
  cases a <;> norm_num
theorem bf {a : Bool} : ¬a = true ↔ a = false := Bool.eq_false_iff.symm
theorem filterSeq (d : GInput p) (x : GPlan p)
    (inactive : ∀ i j, d.eligible j = false → x.delivery i j = false ∧ x.sequence i j = false)
    (i : I p) :
    (∑ j,if d.eligible j then (if x.sequence i j then (1:ℝ) else 0) else 0) =
      ∑ j,b (x.sequence i j) := by
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  · next h => rw [(inactive i j (bf.mp h)).2];rfl
theorem filterQty (d : GInput p) (x : GPlan p)
    (inactive : ∀ i j, d.eligible j = false → x.delivery i j = false ∧ x.sequence i j = false)
    (i : I p) :
    (∑ j,if d.eligible j then d.demand j*(if x.delivery i j then (1:ℝ) else 0) else 0) =
      ∑ j,d.demand j*b (x.delivery i j) := by
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  · next h => simp [(inactive i j (bf.mp h)).1,b,WholeReference.bit]

def absent (d : GInput p) (x : GPlan p) : Prop :=
  ∀ i j, d.arc (some i) j = false → x.time (some i) + x.dwell i + d.truckTime (some i) j - x.time j ≤
      d.mDrive i j * (1 - WholeReference.trucksUsing x (some i) j)

theorem same (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ (submitted p).feasible d x ∧ absent d x := by
  dsimp only [gold,model,submitted]
  simp only [bz,bf]
  constructor
  · rintro ⟨ar,off,one,out,flow,energy,launch,bal,pair,seq,fan,load,cap,dep,drive,fly,link,dwell,clock,equip⟩
    simp only [filterSeq d x off,filterQty d x off]
    refine ⟨⟨?_,fun i j e => (off i j e).1,?_,one,fun k => (out k).1,fun v k => flow k v,energy,
      fun i k => launch k i,fun k => (out k).2,equip,bal,
      fun i j q => ((pair i j q.2).1 q.1).1,fun i j q => (pair i j q.2).2 q.1,
      fun l i j q => ((pair i j q.2).1 q.1).2.1 l,fun i j q => ((pair i j q.2).1 q.1).2.2,
      seq,fan,load,cap,dep,fun i j _ => drive i j,fun i j h => (fly i j h).1,
      fun l i j q => link l i j q.1 q.2,dwell,fun i j h => (fly i j h).2,clock⟩,
      fun i j _ => drive i j⟩
    · exact fun i j k e => bf.mp (fun t => bf.mpr e (ar k i j t))
    · intro i j e
      by_contra n
      exact bf.mpr (off i j (bf.mp n)).2 e
  · rintro ⟨⟨ar,off,eligible,one,out,flow,energy,launch,mounted,equip,bal,pa,pb,pc,pd,seq,fan,load,cap,
      dep,drive,fly,link,dwell,back,clock⟩,extra⟩
    have inactive (i j : I p) (e : d.eligible j = false) :
        x.delivery i j = false ∧ x.sequence i j = false :=
      ⟨off i j e,bf.mp (fun w => bf.mpr e (eligible i j w))⟩
    simp only [filterSeq d x inactive,filterQty d x inactive] at seq fan load
    refine ⟨?_,inactive,one,fun k => ⟨out k,mounted k⟩,fun k v => flow v k,energy,fun k i => launch i k,bal,
       fun i j e => ⟨fun h => ⟨pa i j ⟨h,e⟩,fun l => pc l i j ⟨h,e⟩,pd i j ⟨h,e⟩⟩,
       fun h => pb i j ⟨h,e⟩⟩,seq,fan,load,cap,dep,?_,fun i j h => ⟨fly i j h,back i j h⟩,
       fun l i j u v => link l i j ⟨u,v⟩,dwell,clock,equip⟩
    · intro k i j e
      by_contra n
      exact bf.mpr (ar i j k (bf.mp n)) e
    · intro i j
      by_cases q : d.arc (some i) j = true
      · exact drive i j q
      · exact extra i j (bf.mp q)

theorem cost (d : GInput p) (x : GPlan p) (h : (gold p).feasible d x) :
    (gold p).value d x = (submitted p).value d x := by
  dsimp only [gold,model,submitted]
  apply congrArg₂ (·+·) _ rfl
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  · next n =>
    have e : WholeReference.trucksUsing x i j = 0 :=
        Finset.sum_eq_zero (fun k _ => (bz _).mpr (bf.mp (fun z => n (h.1 k i j z))))
    rw [e,mul_zero]


end
