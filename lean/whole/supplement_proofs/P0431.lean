import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

open scoped BigOperators
open WholeReference
namespace Supplemental
noncomputable section
structure BinaryRows (p : Parameter) where
  pick : Slot p → Finset (Kind p)
  time : Slot p → Nat
  eta : Later p → ℝ
  gamma : Later p → Sample p → ℝ
  eta0 : ℝ
  gamma0 : Sample p → ℝ
def decode {p} (y : BinaryRows p) (h : ∀ i,(y.pick i).card=1) : Raw p :=
  ⟨⟨fun i=>Classical.choose (Finset.card_eq_one.mp (h i)),y.time⟩,y.eta,y.gamma,y.eta0,y.gamma0⟩
theorem support {p} (y : BinaryRows p) (h : ∀ i,(y.pick i).card=1) (i) :
    y.pick i={(decode y h).patient i} := Classical.choose_spec (Finset.card_eq_one.mp (h i))
def encode {p} (x : Raw p) : BinaryRows p := ⟨fun i=>{x.patient i},x.time,x.eta,x.gamma,x.etaOvertime,x.gammaOvertime⟩
theorem back {p} (x : Raw p) (h) : decode (encode x) h=x := by
  have pt : (decode (encode x) h).patient=x.patient := by
    funext i;exact Finset.singleton_injective (support (encode x) h i).symm
  cases x with
  | mk plan e g eo go =>
    cases plan
    simp only [decode,encode,Raw.mk.injEq,Plan.mk.injEq]
    exact ⟨⟨pt,trivial⟩,trivial,trivial,trivial,trivial⟩
def adjacent {p} (y : BinaryRows p) := ∀ i : Later p,y.time i.castSucc≤y.time i.succ
theorem timeIff {p} (y : BinaryRows p) : adjacent y ↔ Monotone y.time := by
  constructor
  · intro h a b hab
    have step (n : Nat) (hn : n<p.later+1) (an : a.val≤n) : y.time a≤y.time ⟨n,hn⟩ := by
      induction n with
      | zero => have e:a=⟨0,hn⟩:=Fin.ext (Nat.eq_zero_of_le_zero an);subst a;exact le_rfl
      | succ n ih =>
        by_cases eqn:a.val=n+1
        · have e:a=⟨n+1,hn⟩:=Fin.ext eqn;subst a;exact le_rfl
        · exact (ih (by omega) (by omega)).trans (h ⟨n,by omega⟩)
    exact step b.val b.isLt hab
  · intro h i;exact h (show i.castSucc≤i.succ from Nat.le_succ _)
def rowService {p} (d : Input p) (y : BinaryRows p) (t : Slot p) (stop : Nat) (n : Sample p) :=
  ∑ l : Slot p, if t.val≤l.val ∧ l.val<stop then ∑ j ∈ y.pick l,d.sample l j n else 0
def rows {p} (d : Input p) (y : BinaryRows p) : Prop :=
  (∀ j, (∑ l, if j∈y.pick l then 1 else 0 : Nat)=d.count j) ∧
  (∀ l,y.time l≤d.horizon) ∧ adjacent y ∧
  (∀ i : Later p,empirical d (y.eta i) (y.time i.succ) (y.gamma i)≤(∑ j ∈ y.pick i.succ,d.tolerance j) -
    (d.radius/d.beta)* Real.rpow (i.succ.val:ℝ) ((d.exponent-1)/d.exponent)) ∧
  (∀ (i : Later p) n t,t<i.succ → (y.time t:ℝ)+rowService d y t i.succ.val n≤y.gamma i n) ∧
  (∀ i n,(y.time i.succ:ℝ)≤y.gamma i n) ∧ (∀ i n,y.eta i≤y.gamma i n) ∧
  (∀ n,(d.horizon:ℝ)≤y.gamma0 n) ∧
  (∀ n t,(y.time t:ℝ)+rowService d y t (p.later+1) n≤y.gamma0 n) ∧
  (∀ n,y.eta0≤y.gamma0 n)
def submitted (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _=>{y : BinaryRows p // ∀ i,(y.pick i).card=1}
  accepts := accept
  feasible := fun d y=>rows d y.val
  observe := fun _ y=>(decode y.val y.property).toPlan
  value := fun d y=>empirical d y.val.eta0 d.horizon y.val.gamma0
  sense := .min
theorem rowIff {p} (d : Input p) (y : BinaryRows p) (h) : rows d y ↔ feasible d (decode y h) := by
  simp only [rows,feasible,timeIff,Monotone,rowService,serviceSum,support y h,Finset.sum_singleton,Finset.mem_singleton]
  simp only [eq_comm (b:=(decode y h).patient _)]
  rfl
theorem certificate (p : Parameter) : ModelJudge.Equivalent (model p) (submitted p) := by
  apply ModelJudge.equivalentOfTransfers (a:=model p) (b:=submitted p) rfl (fun _=>Iff.rfl)
  · intro d _ x hx
    have h : ∀ i,((encode x).pick i).card=1 := fun _=>Finset.card_singleton _
    have e:=back x h
    exact ⟨⟨encode x,h⟩,(rowIff d _ h).mpr (e.symm ▸ hx),congrArg Raw.toPlan e,rfl⟩
  · intro d _ y hy;exact ⟨decode y.val y.property,(rowIff d _ y.property).mp hy,rfl,rfl⟩
#print axioms certificate
end
end Supplemental
