import PlanGraph
import Submission
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace Signal477
open WholeReference PlanGraph
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500
attribute [local instance] Classical.propDecidable
variable {p : Parameter}

-- A local stage belongs to the supplied red set exactly when the
-- corresponding absolute prediction index belongs to the closed interval.
theorem shift (d : Input p) (t : Stage p) :
    (d.redStart - (d.step : ℝ) ≤ (t.val : ℝ) ∧
      (t.val : ℝ) ≤ d.redEnd - (d.step : ℝ)) ↔
    (d.redStart ≤ (d.step + t.val : Nat) ∧
      (d.step + t.val : Nat) ≤ d.redEnd) := by
  rw [Nat.cast_add, sub_le_iff_le_add, le_sub_iff_add_le, add_comm (t.val : ℝ)]

def pack (d : Input p) (x : Decision p) (a b : Nat → ℝ) : (submitted p).Raw d :=
  (x.accel,a,b,x.Q,x.P,x.vector,x.s,x.r,x.liftedState,x.liftedAction)

theorem quadratic {n} (z : Vec n) (C : Mat n) :
    dot z (act C z) = ∑ i, ∑ j, z i * C i j * z j := by
  simp only [dot, act, Finset.mul_sum, mul_assoc]

theorem cost (d : Input p) (x : Decision p) (a b : Nat → ℝ) :
    (submitted p).value d (pack d x a b) = (model p).value d x := by
  dsimp only [submitted, pack, model]
  apply Finset.sum_congr rfl
  intro t _
  have hm : (∑ i, ∑ j, x.Q t i j * (d.gammaFour * d.covariance t i j -
      d.mean t i * d.mean t j)) =
      d.gammaFour * frob (d.covariance t) (x.Q t) - dot (d.mean t) (act (x.Q t) (d.mean t)) := by
    simp only [frob, quadratic, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hm]
  unfold frob dot
  ring

def col (u v h : ℝ) (i : Fin 4) : ℝ :=
  if i=0 then u+h*v else if i=1 then v else if i=2 then u else v

def left (M : Mat 4) : Mat 4 := fun i j => M i j - if i=j then 1 else 0

def rows (d : Input p) (x : Decision p) (a b : Nat → ℝ) (t : Stage p) : Prop :=
  let k := t.val
  let h := d.minGapTime
  let u := a k
  let v := b k
  let M := x.Q t
  let L := x.liftedState t
  let Y := x.P t
  let m := x.vector t
  let e := x.accel t
  let w := fun i => col u v h i - 1/2 * (m i + act M (d.mean t) i)
  let c := x.r t - 2 * L 0 0 - 2*h*L 0 1 - (h^2+2)*L 1 1 - x.liftedAction t
  (a (k+1) = u + v*d.dt + 1/2*e*d.dt^2 ∧ b (k+1) = v + e*d.dt) ∧
  (d.loAccel ≤ e ∧ e ≤ d.hiAccel) ∧ v ≤ d.limit ∧
  (∀ z : Vec 4, 0 ≤ ∑ i, ∑ j, z i * M i j * z j) ∧
  (∀ z : Vec 2, 0 ≤ ∑ i, ∑ j, z i * L i j * z j) ∧
  (0 ≤ x.liftedAction t ∧ 0 ≤ x.r t) ∧
  (∀ z : Vec 4, ∀ f : ℝ, 0 ≤ (∑ i, ∑ j, z i * left M i j * z j) + 2*f*dot w z + c*f^2) ∧
  (∀ z : Vec 4, ∀ f : ℝ, 0 ≤ (∑ i, ∑ j, z i * Y i j * z j) + 2*f*dot m z + x.s t*f^2) ∧
  u+h*v+Real.sqrt (d.safeCov t 0 0*d.gammaTwo/(1-d.gammaTwo)) ≤ d.precedingMean t 0-d.jamSpacing ∧
  (d.redStart ≤ (d.step+k:Nat) ∧ (d.step+k:Nat) ≤ d.redEnd →
    u+Real.sqrt (d.signalCov t 0 0*d.gammaOne/(1-d.gammaOne)) ≤ d.precedingMean t 0-d.jamSpacing) ∧
  sym M ∧ sym Y ∧ sym L

theorem byStage (d : Input p) (x : Decision p) (a b : Nat → ℝ) :
    (submitted p).feasible d (pack d x a b) ↔
    (a 0=d.current 0 ∧ b 0=d.current 1) ∧ ∀ t, rows d x a b t := by
  simp only [submitted, pack, rows, forall_and, sym, dot, act, left, col]

theorem red (u s g m j : ℝ) :
    u+Real.sqrt (s*g/(1-g)) ≤ m-j ↔ Real.sqrt (g/(1-g)*s)+u-m ≤ -j := by
  rw [show s*g/(1-g) = g/(1-g)*s by ring]
  constructor <;> intro he <;> linarith

theorem safe (u v s g m j : ℝ) :
    u+v+Real.sqrt (s*g/(1-g)) ≤ m-j ↔ Real.sqrt (g/(1-g)*s)+u+v-m ≤ -j := by
  rw [red, ← add_assoc]

theorem leftSym {M : Mat 4} (h : sym M) : sym (left M) := by
  intro i j
  unfold left
  by_cases he : i = j
  · subst i
    rfl
  · simp [h i j, he, Ne.symm he]

theorem compare (d : Input p) (x : Decision p) (a b : Nat → ℝ)
    (ha : ∀ t : Date p, a t.val=x.state t 0)
    (hb : ∀ t : Date p, b t.val=x.state t 1) (t : Stage p) :
    rows d x a b t ↔ stageOK d x t := by
  have a0 : a t.val = x.state t.castSucc 0 := ha t.castSucc
  have a1 : a (t.val+1) = x.state t.succ 0 := ha t.succ
  have b0 : b t.val = x.state t.castSucc 1 := hb t.castSucc
  have b1 : b (t.val+1) = x.state t.succ 1 := hb t.succ
  have vec (w h s : ℝ) : w-1/2*(h+s) = (-h-s)/2+w := by ring
  have up (u v e h : ℝ) : u+v*h+h^2*(1/2*e) = u+h*v+h^2/2*e := by ring
  have tr (hL : sym (x.liftedState t)) :
      x.r t - 2 * x.liftedState t 0 0 - 2*d.minGapTime*x.liftedState t 0 1 -
      (d.minGapTime^2+2)*x.liftedState t 1 1 - x.liftedAction t =
      x.r t - (2*x.liftedState t 0 0 + d.minGapTime*x.liftedState t 1 0 +
        d.minGapTime*x.liftedState t 0 1 + (d.minGapTime^2+2)*x.liftedState t 1 1) -
      x.liftedAction t := by
    rw [hL 1 0]
    ring
  by_cases hL : sym (x.liftedState t)
  · simp only [rows, stageOK, psd, bordered, quadratic, tr hL, a0,a1,b0,b1,safe,red,
      ← add_assoc (Real.sqrt _) _ _,
      vec, up, mul_comm (x.accel t) d.dt, mul_comm _ (_ ^ (2:Nat)), and_imp, col, left]
    constructor
    · rintro ⟨⟨ad,bd⟩,⟨lo,hi⟩,lim,q,l,⟨la,r⟩,bs,byy,sa,si,qm,ym,lm⟩
      exact ⟨⟨qm,q⟩,r,⟨ym,byy⟩,⟨lm,l⟩,la,⟨leftSym qm,bs⟩,si,sa,ad,bd,lo,hi,lim⟩
    · rintro ⟨⟨qm,q⟩,r,⟨ym,byy⟩,⟨lm,l⟩,la,⟨_,bs⟩,si,sa,ad,bd,lo,hi,lim⟩
      exact ⟨⟨ad,bd⟩,⟨lo,hi⟩,lim,q,l,⟨la,r⟩,bs,byy,sa,si,qm,ym,lm⟩
  · simp [rows,stageOK,psd,hL]

theorem exactRows (d : Input p) (x : Decision p) (a b : Nat → ℝ)
    (ha : ∀ t : Date p, a t.val=x.state t 0)
    (hb : ∀ t : Date p, b t.val=x.state t 1) :
    (submitted p).feasible d (pack d x a b) ↔ (model p).feasible d x := by
  rw [byStage]
  have hu : a 0 = x.state 0 0 := ha 0
  have hv : b 0 = x.state 0 1 := hb 0
  rw [hu,hv]
  apply and_congr _ (forall_congr' (compare d x a b ha hb))
  constructor
  · rintro ⟨h0,h1⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · change x.state 0 = d.current → _
    intro h
    rw [h]
    exact ⟨rfl,rfl⟩

def extend (x : Decision p) (i : Fin 2) (n : Nat) : ℝ :=
  if h : n < p.horizon+2 then x.state ⟨n,h⟩ i else 0

theorem atDate (x : Decision p) (i : Fin 2) (t : Date p) :
    extend x i t.val = x.state t i := by
  simp only [extend, dif_pos t.isLt]

theorem equivalent : ∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d _ x hx
    exact ⟨pack d x (extend x 0) (extend x 1),
      (exactRows d x _ _ (atDate x 0) (atDate x 1)).mpr hx, rfl, cost d x _ _⟩
  · intro d _ y hy
    rcases y with ⟨e,a,b,M,Y,m,s,r,L,l⟩
    let x : Decision p := ⟨e,(fun t i => if i=0 then a t.val else b t.val),M,Y,m,r,s,l,L⟩
    have ha : ∀ t : Date p, a t.val=x.state t 0 := by intro t; rfl
    have hb : ∀ t : Date p, b t.val=x.state t 1 := by intro t; rfl
    exact ⟨x,(exactRows d x a b ha hb).mp hy,rfl,(cost d x a b).symm⟩

end
end Signal477
#print axioms Signal477.shift
#print axioms Signal477.cost
#print axioms Signal477.byStage
#print axioms Signal477.compare
#print axioms Signal477.exactRows
#print axioms Signal477.equivalent
