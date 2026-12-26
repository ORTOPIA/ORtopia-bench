import Proof
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6600
set_option linter.unusedVariables false
noncomputable section
open WholeReference Classical
attribute [local instance] Classical.propDecidable
open scoped BigOperators
namespace R15
-- 题面称从客户到任意节点的卡车弧，原稿 truckTime 限定为 A 与客户出发节点对的交集。
open private WholeReference.bit WholeReference.trucksUsing WholeReference.mountedCount WholeReference.launchCount WholeReference.arrivals from WholeReference
variable {p : GParam}
def corrected (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => ∀ i, d.arc i i = false
  feasible := fun d x =>
    (∀ k i j, x.drive k i j = true → d.arc i j = true) ∧
    (∀ i j, d.eligible j = false → x.delivery i j = false ∧ x.sequence i j = false) ∧
    (∀ j : I p, (∑ k, WholeReference.arrivals x k (some j)) + (∑ i, WholeReference.bit (x.delivery i j)) = 1) ∧
    (∀ k, (∑ j : I p, WholeReference.bit (x.drive k none (some j))) ≤ 1 ∧ WholeReference.mountedCount x k ≤ (d.mountCap : ℝ)) ∧
    (∀ k (j : V p), WholeReference.arrivals x k j = ∑ i, WholeReference.bit (x.drive k j i)) ∧
    (∀ i j, d.eligible j = true → WholeReference.bit (x.delivery i j) ≤ WholeReference.launchCount x i ∧
      WholeReference.bit (x.delivery i j) ≤ WholeReference.bit (d.energyOK i j)) ∧
    (∀ k i, WholeReference.bit (x.launch k i) ≤ WholeReference.mountedCount x k ∧ WholeReference.bit (x.launch k i) ≤ WholeReference.arrivals x k (some i)) ∧
    (∀ j, d.eligible j = true → (∑ i, WholeReference.bit (x.delivery i j)) = ∑ i, WholeReference.bit (x.sequence i j)) ∧
    (∀ i j, d.eligible j = true →
      (d.eligible i = true → WholeReference.bit (x.sequence i j) + WholeReference.launchCount x i ≤ 1 + WholeReference.bit (x.delivery i j) ∧
        (∀ l, WholeReference.bit (x.delivery l i) - WholeReference.bit (x.delivery l j) ≤ 1 + WholeReference.launchCount x i - WholeReference.bit (x.sequence i j)) ∧
        WholeReference.bit (x.sequence i j) ≤ (∑ l, WholeReference.bit (x.delivery l i)) + WholeReference.launchCount x i) ∧
      (d.eligible i = false → WholeReference.bit (x.sequence i j) ≤ WholeReference.bit (x.delivery i j))) ∧
    (∀ i k, (∑ j, WholeReference.bit (x.sequence i j)) ≤ WholeReference.mountedCount x k + d.mCount * (1 - WholeReference.bit (x.launch k i))) ∧
    (∀ i, (∑ j, WholeReference.bit (x.sequence i j)) ≤ 1 + d.mFanout * WholeReference.launchCount x i) ∧
    (∀ j k, 0 ≤ x.allocated k j ∧ d.demand j + (∑ i, d.demand i * WholeReference.bit (x.delivery j i)) -
      x.allocated k j ≤ d.mLoad j * (1 - WholeReference.arrivals x k (some j))) ∧
    (∀ k, (∑ j, x.allocated k j) + d.droneWeight * WholeReference.mountedCount x k ≤ d.truckCap) ∧
    (∀ j : I p, d.truckTime none (some j) - x.time (some j) ≤ d.mDepart j * (1 - WholeReference.trucksUsing x none (some j))) ∧
    (∀ i j, d.arc (some i) j = true → x.time (some i) + x.dwell i + d.truckTime (some i) j - x.time j ≤
      d.mDrive i j * (1 - WholeReference.trucksUsing x (some i) j)) ∧
    (∀ i j, d.eligible j = true → x.time (some i) + d.prep + d.flightTime i j - x.time (some j) ≤
      d.mFlight i j * (2 - WholeReference.bit (x.sequence i j) - WholeReference.bit (x.delivery i j)) ∧
      x.time (some j) + d.droneService j + d.flightTime j i - x.time (some i) - x.dwell i ≤
      d.mReturn i j * (1 - WholeReference.bit (x.delivery i j))) ∧
    (∀ l i j, d.eligible i = true → d.eligible j = true →
      x.time (some i) + d.droneService i + d.flightTime i l + d.prep + d.flightTime l j - x.time (some j) ≤
      d.mSequence i j l * (2 - WholeReference.bit (x.sequence i j) - WholeReference.bit (x.delivery l i))) ∧
    (∀ i, 0 ≤ x.dwell i ∧ d.truckService i * (∑ k, WholeReference.arrivals x k (some i)) ≤ x.dwell i) ∧
    (∀ i, 0 ≤ x.time i ∧ x.time i ≤ d.deadline i) ∧ (∀ id, (∑ k, WholeReference.bit (x.mounted k id)) ≤ 1)
  observe := fun _ x => x
  value := fun d x => (∑ i, ∑ j, d.truckTime i j * WholeReference.trucksUsing x i j) + (∑ i, x.dwell i)
  sense := .min
theorem same (d : GInput p) (x : GPlan p) :
    (corrected p).feasible d x ↔ (submitted p).feasible d x := by
  dsimp only [corrected,submitted]
  simp only [bz,bf]
  constructor
  · rintro ⟨ar,off,one,out,flow,energy,launch,bal,pair,seq,fan,load,cap,dep,drive,fly,link,dwell,clock,equip⟩
    simp only [filterSeq d x off,filterQty d x off]
    refine ⟨?_,fun i j e => (off i j e).1,?_,one,fun k => (out k).1,fun v k => flow k v,energy,
      fun i k => launch k i,fun k => (out k).2,equip,bal,
      fun i j q => ((pair i j q.2).1 q.1).1,fun i j q => (pair i j q.2).2 q.1,
      fun l i j q => ((pair i j q.2).1 q.1).2.1 l,fun i j q => ((pair i j q.2).1 q.1).2.2,
      seq,fan,load,cap,dep,drive,fun i j h => (fly i j h).1,
      fun l i j q => link l i j q.1 q.2,dwell,fun i j h => (fly i j h).2,clock⟩
    · exact fun i j k e => bf.mp (fun t => bf.mpr e (ar k i j t))
    · intro i j e
      by_contra n
      exact bf.mpr (off i j (bf.mp n)).2 e
  · rintro ⟨ar,off,eligible,one,out,flow,energy,launch,mounted,equip,bal,pa,pb,pc,pd,seq,fan,load,cap,
      dep,drive,fly,link,dwell,back,clock⟩
    have inactive (i j : I p) (e : d.eligible j = false) :
        x.delivery i j = false ∧ x.sequence i j = false :=
      ⟨off i j e,bf.mp (fun w => bf.mpr e (eligible i j w))⟩
    simp only [filterSeq d x inactive,filterQty d x inactive] at seq fan load
    refine ⟨?_,inactive,one,fun k => ⟨out k,mounted k⟩,fun k v => flow v k,energy,fun k i => launch i k,bal,
       fun i j e => ⟨fun h => ⟨pa i j ⟨h,e⟩,fun l => pc l i j ⟨h,e⟩,pd i j ⟨h,e⟩⟩,
       fun h => pb i j ⟨h,e⟩⟩,seq,fan,load,cap,dep,drive,fun i j h => ⟨fly i j h,back i j h⟩,
       fun l i j u v => link l i j ⟨u,v⟩,dwell,clock,equip⟩
    · intro k i j e
      by_contra n
      exact bf.mpr (ar i j k (bf.mp n)) e

theorem cost (d : GInput p) (x : GPlan p) (h : (corrected p).feasible d x) :
    (corrected p).value d x = (submitted p).value d x := by
  dsimp only [corrected,submitted]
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


theorem result (p : GParam) : PlanGraph.Equivalent (corrected p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x hx
    exact ⟨x,(same d x).mp hx,rfl,(cost d x hx).symm⟩
  · intro d _ x hx
    have e := (same d x).mpr hx
    exact ⟨x,e,rfl,cost d x e⟩
end R15
end
#check R15.result
#print axioms R15.result

