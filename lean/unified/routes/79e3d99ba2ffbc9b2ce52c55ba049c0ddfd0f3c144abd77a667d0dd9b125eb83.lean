import Proof
-- counter 同一时刻和库存，公开参考历史额外泄露独立布尔信号。两条路径可定不同价，无法还原为时间库存规则。
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
namespace InventorySignal
abbrev q : GParam := ⟨1,1,Bool,Bool⟩
def d : GInput q :=
  ⟨fun _ => 1,fun v => ∀ i, v i = 0 ∨ v i = 1,fun _ _ => 1,fun _ _ _ _ => 0,
   fun _ w _ => w,fun _ _ n _ => if n = 0 then 1 else 0, fun _ e => ∀ w, e w,
   fun _ f => (f true + f false)/2⟩
def x : GPlan q := ⟨fun w _ => if w = true then 1 else 0⟩
theorem accepted : (gold q).accepts d := by
  refine ⟨by decide,by decide,fun _ => zero_le_one,?_⟩
  intro v h i
  refine ⟨?_,zero_le_one⟩
  rcases h i with z|z
  · exact z.ge
  · exact z.symm ▸ zero_le_one
theorem feasible : (gold q).feasible d x := by
  refine ⟨?_,?_⟩
  · intro w i
    cases w <;> simp [d,x]
  · change ∀ w : Bool, _
    intro w
    refine ⟨fun _ => rfl,?_⟩
    intro t i
    have ht : t.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t.isLt)
    simp [d, ht]
end InventorySignal
open InventorySignal
theorem R14result : ¬ (∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p)) := by
  intro h
  obtain ⟨y,hy,eq,_⟩ := ((h q).2 d accepted _ _).mp ⟨x,feasible,rfl,rfl⟩
  change y.1 = x at eq
  let t : Fin q.nPeriod := ⟨0,by decide⟩
  let i : Fin q.nItem := ⟨0,by decide⟩
  have a := hy.2.2.1 true t i
  have b := hy.2.2.1 false t i
  change y.1.post true i = y.2 t (fun _ => 1) i at a
  change y.1.post false i = y.2 t (fun _ => 1) i at b
  have z := a.trans b.symm
  rw [eq] at z
  exact one_ne_zero z
namespace DistinctValues
def prices : GInput q :=
  ⟨fun _ => 1, fun v => ∀ i, v i = 1 ∨ v i = 2,
   fun v i => if v i = 1 then 1 else 1/2,
   fun w _ v i => if v i = 1 then 0 else if w = true then 1/2 else -1/2,
   fun _ w _ => w,fun f w n i => if n = 0 then 1 else if f w i = 1 then 0
      else if w = true then 0 else 1,fun _ e => ∀ w, e w,
   fun _ f => (f true + f false)/2⟩
def fullPrice : GPlan q := ⟨fun w _ => if w = true then 2 else 1⟩
theorem ok : (gold q).accepts prices := by
  refine ⟨by decide,by decide,fun _ => zero_le_one,?_⟩
  intro v h i
  rcases h i with h|h <;> norm_num [prices,h]
theorem can : (gold q).feasible prices fullPrice := by
  refine ⟨?_,?_⟩
  · intro w i
    cases w <;> simp [prices,fullPrice]
  · change ∀ w : Bool, _
    intro w
    refine ⟨fun _ => rfl,?_⟩
    intro t i
    have ht : t.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ t.isLt)
    cases w <;> norm_num [prices,fullPrice,ht]
end DistinctValues
open DistinctValues
theorem R14separation :
    ∃ (p : GParam) (d : GInput p), (gold p).accepts d ∧ (submitted p).accepts d ∧
      (∃ x, (gold p).feasible d x ∧ 3/2 ≤ (gold p).value d x) ∧
      ¬ (∃ y, (submitted p).feasible d y ∧ 3/2 ≤ (submitted p).value d y) := by
  refine ⟨q,prices,ok,True.intro,⟨fullPrice,can,?_⟩,?_⟩
  · dsimp only [gold,WholeReference.model]
    norm_num [prices,fullPrice,q,Fin.sum_univ_one]
  · rintro ⟨y,hy,hv⟩
    let t : Fin q.nPeriod := ⟨0,by decide⟩
    let i : Fin q.nItem := ⟨0,by decide⟩
    have a := hy.2.2.1 true t i
    have b := hy.2.2.1 false t i
    change y.1.post true i = y.2 t (fun _ => 1) i at a
    change y.1.post false i = y.2 t (fun _ => 1) i at b
    have z := a.trans b.symm
    have h := hy.2.1 false i
    dsimp only [submitted] at hv
    change y.1.post true 0 = y.1.post false 0 at z
    change y.1.post false 0 = 1 ∨ y.1.post false 0 = 2 at h
    rcases h with h | h <;> norm_num [prices,Fin.sum_univ_one,z,h] at hv
end
#print axioms R14result
#check R14result
#print axioms R14separation
#check R14separation
