import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Constructions.Prod.Basic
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
-- import Mathlib.Analysis.SpecialFunctions.Integrals
-- import Mathlib.MeasureTheory.Constructions.Prod.Basic
namespace Loop
variable {p : GParam}
def inside (d : GInput p) (z : ℝ) := 0 ≤ z ∧ z < d.circumference
def wrap (l z : ℝ) := if z < 0 then z+l else if z ≥ l then z-l else z
/-- For z ≤ y, exactly the seven allowed translation squares can be used,
excluding the crossing of the left and right exterior copies. -/
def covered (l a b : ℝ) : Prop :=
  ∀ z y, a < z → z < y → y < b → -l ≤ z ∧ y < 2*l ∧ (0 ≤ z ∨ y < l)

theorem geometry (l a b : ℝ) (hl : 0 < l) (hab : a < b) :
    (-l ≤ a ∧ b ≤ 2*l ∧ (0 ≤ a ∨ b ≤ l)) ↔ covered l a b := by
  constructor
  · rintro ⟨lo,hi,alt⟩ z y za _ yb
    exact ⟨lo.trans za.le,lt_of_lt_of_le yb hi,
      alt.imp (fun e => e.trans za.le) (fun e => lt_of_lt_of_le yb e)⟩
  · intro h
    constructor
    · by_contra hn
      have e := lt_of_not_ge hn
      obtain ⟨z,az,zb⟩ := exists_between (lt_min hab e)
      obtain ⟨y,zy,yb⟩ := exists_between (lt_of_lt_of_le zb (min_le_left _ _))
      exact (not_lt_of_ge (h z y az zy yb).1) (lt_of_lt_of_le zb (min_le_right _ _))
    constructor
    · by_contra hn
      have e := lt_of_not_ge hn
      obtain ⟨y,ay,yb⟩ := exists_between (max_lt hab e)
      obtain ⟨z,az,zy⟩ := exists_between (lt_of_le_of_lt (le_max_left _ _) ay)
      exact (not_lt_of_ge (le_trans (le_max_right _ _) ay.le)) (h z y az zy yb).2.1
    · by_cases e : 0 ≤ a
      · exact Or.inl e
      right
      by_contra hn
      obtain ⟨z,az,zn⟩ := exists_between (lt_of_not_ge e)
      obtain ⟨y,yl,yb⟩ := exists_between (lt_of_not_ge hn)
      exact (h z y az (zn.trans (hl.trans yl)) yb).2.2.elim
        (not_le.mpr zn) (not_lt.mpr yl.le)

def base (d : GInput p) (cw : Bool) (u : ℝ) :=
  if cw then d.integral (u-d.circumference/2) u (fun a =>
    d.integral u (a+d.circumference/2) (d.demand a))
  else d.integral u (u+d.circumference/2) (fun a =>
    d.integral (a-d.circumference/2) u (d.demand a))

def flow (d : GInput p) (x : GPlan p) (cw : Bool) (u : ℝ) :=
  let n := x.bay u
  let s := x.spacing u
  let j := d.integral (u-n*s/2) (u+n*s/2) (fun a => d.integral a (u+n*s/2) (d.demand a))
  let b := fun m : ℝ => ((m-1)*(n-1)^2)/(m*n^3*s)*j
  base d cw u + n*s*(b x.linesC + b x.linesA)/2

def peak (d : GInput p) (x : GPlan p) (cw : Bool) :=
  ∃ u, inside d u ∧ 0 < flow d x cw u ∧
    (∀ v, inside d v → flow d x cw v ≤ flow d x cw u) ∧
    (if cw then x.headC else x.headA) ≤ d.capacity / flow d x cw u

end Loop


namespace BeyondCopies
open Loop MeasureTheory Set

/-- The seven translated demand squares, viewed as two blocks of
    four squares overlapping exactly in the central square. -/
def seven (l : ℝ) : Set (ℝ × ℝ) :=
  (Ico (-l) l ×ˢ Ico (-l) l) ∪ (Ico 0 (2*l) ×ˢ Ico 0 (2*l))
def bayDomain (a b : ℝ) : Set (ℝ × ℝ) :=
  {q | a ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b}
def area (s : Set (ℝ × ℝ)) := (volume.prod volume) s

theorem measureCriterion (l a b : ℝ) (hl : 0 < l) (hab : a < b) :
    area (bayDomain a b \ seven l) = 0 ↔ covered l a b := by
  constructor
  · intro h z y az zy yb
    by_contra bad
    have inc : Ioo a z ×ˢ Ioo y b ⊆ bayDomain a b \ seven l := by
      rintro ⟨i,j⟩ ⟨⟨ai,iz⟩,⟨yj,jb⟩⟩
      change a < i at ai
      change i < z at iz
      change y < j at yj
      change j < b at jb
      refine ⟨⟨ai.le,(iz.trans (zy.trans yj)).le,jb.le⟩,?_⟩
      rintro (⟨⟨li,_⟩,⟨_,jl⟩⟩|⟨⟨li,_⟩,⟨_,jl⟩⟩)
      · have lo : -l ≤ z := le_trans li iz.le
        have hi : y < l := yj.trans jl
        exact bad ⟨lo,by linarith,Or.inr hi⟩
      · have lo : 0 ≤ z := le_trans li iz.le
        exact bad ⟨by linarith,yj.trans jl,Or.inl lo⟩
    have zero := measure_mono_null inc h
    rw [Measure.prod_prod] at zero
    have ha := (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr az)).ne'
    have hb := (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr yb)).ne'
    exact mul_ne_zero ha hb zero
  · intro h
    obtain ⟨lo,hi,alt⟩ := (geometry _ _ _ hl hab).mpr h
    have inc : bayDomain a b \ seven l ⊆ (Set.univ : Set ℝ) ×ˢ {b} := by
      rintro ⟨z,y⟩ ⟨⟨az,zy,yb⟩,outside⟩
      change a ≤ z at az
      change z ≤ y at zy
      change y ≤ b at yb
      refine ⟨Set.mem_univ _,?_⟩
      rcases lt_or_eq_of_le yb with hy|hy
      · exfalso
        apply outside
        rcases alt with ht|ht
        · exact Or.inr ⟨⟨ht.trans az,lt_of_le_of_lt zy (hy.trans_le hi)⟩,
            ⟨(ht.trans az).trans zy,hy.trans_le hi⟩⟩
        · exact Or.inl ⟨⟨lo.trans az,lt_of_le_of_lt zy (hy.trans_le ht)⟩,
            ⟨(lo.trans az).trans zy,hy.trans_le ht⟩⟩
      · exact hy
    exact measure_mono_null inc (by rw [Measure.prod_prod]; simp)

end BeyondCopies
open Loop BeyondCopies MeasureTheory Set
open scoped BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {p : GParam}


open WholeReference
def m (x : GPlan p) (cw : Bool) : ℝ := if cw then x.linesC else x.linesA
def h (x : GPlan p) (cw : Bool) := if cw then x.headC else x.headA
def P (d : GInput p) (cw : Bool) (u : ℝ) :=
  d.integral (if cw then u else u-d.circumference/2) (if cw then u+d.circumference/2 else u) (d.demand u)
def Q (d : GInput p) (cw : Bool) (u : ℝ) :=
  d.integral (if cw then u-d.circumference/2 else u) (if cw then u else u+d.circumference/2) (fun a => d.demand a u)
def A (d : GInput p) := d.integral 0 d.circumference
def F (d : GInput p) := d.finiteLine d.circumference
def onRing (d : GInput p) := Ico 0 d.circumference
def measured (d : GInput p) :=
  (∀ f, A d f = ∫ u in onRing d, f u) ∧
  (∀ f, F d f ↔ Integrable f (volume.restrict (onRing d))) ∧
  ∀ cw, A d (P d cw) = A d (Q d cw) ∧ 0 ≤ A d (P d cw)
def low (x : GPlan p) (u : ℝ) := u-x.bay u*x.spacing u/2
def high (x : GPlan p) (u : ℝ) := u+x.bay u*x.spacing u/2
def triangle (d : GInput p) (x : GPlan p) (u : ℝ) :=
  d.integral (low x u) (high x u) (fun a => d.integral a (high x u) (d.demand a))
def amount (M N S J : ℝ) := ((M-1)*(N-1)^2)/(M*N^3*S)*J
def b (d : GInput p) (x : GPlan p) (cw : Bool) (u : ℝ) :=
  amount (m x cw) (x.bay u) (x.spacing u) (triangle d x u)
theorem amountEq (M N S J : ℝ) :
  (M-1)*((N-1)*(N-1))*J/(M*(N*N)*N*S) = amount M N S J := by unfold amount;ring
theorem wrapDemand (d : GInput p) (hd : (gold p).accepts d) (i j : ℝ) :
    d.demand (if i < 0 then i+d.circumference else if i ≥ d.circumference then i-d.circumference else i)
      (if j < 0 then j+d.circumference else if j ≥ d.circumference then j-d.circumference else j) = d.demand i j := by
  have pp a t := (hd.2.2 a t).2.1
  have pq a t := (hd.2.2 a t).2.2
  have mp a t : d.demand (a-d.circumference) t = d.demand a t := by
    simpa using (pp (a-d.circumference) t).symm
  have mq a t : d.demand a (t-d.circumference) = d.demand a t := by
    simpa using (pq a (t-d.circumference)).symm
  split_ifs <;> simp only [pp,pq,mp,mq]

def good (d : GInput p) (x : GPlan p) := ∀ u, inside d u → 0 < x.spacing u ∧ 1 ≤ x.bay u
def bays (d : GInput p) (x : GPlan p) :=
  ∀ u, inside d u → area (bayDomain (low x u) (high x u) \ seven d.circumference) = 0
def simple (d : GInput p) (x : GPlan p) :=
  ∀ u, inside d u → -d.circumference ≤ low x u ∧ high x u ≤ 2*d.circumference ∧
    (0 ≤ low x u ∨ high x u ≤ d.circumference)
theorem windowEq (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) (hg : good d x) :
    simple d x ↔ bays d x := by
  refine forall_congr' fun u => imp_congr_right fun e => ?_
  have hu := hg u e
  have st := mul_pos (zero_lt_one.trans_le hu.2) hu.1
  have lt : low x u < high x u := by unfold low high; linarith
  exact (geometry _ _ _ hd.1.1 lt).trans (measureCriterion _ _ _ hd.1.1 lt).symm

def density (d : GInput p) (cw : Bool) (u : ℝ) := P d cw u + Q d cw u
def access (d : GInput p) (x : GPlan p) (u : ℝ) :=
  x.spacing u/(4*d.walkSpeed)*(density d true u + density d false u)
def waitFix (d : GInput p) (x : GPlan p) (u : ℝ) :=
  (m x true-1)*x.headC*density d true u/(2*x.bay u) + (m x false-1)*x.headA*density d false u/(2*x.bay u)
def waitReturn (d : GInput p) (x : GPlan p) (u : ℝ) :=
  (m x false*x.headA-m x true*x.headC)*(b d x true u-b d x false u)/2
def waitGold (d : GInput p) (x : GPlan p) (u : ℝ) :=
  -((m x true-1)*x.headC*density d true u+(m x false-1)*x.headA*density d false u)/(2*x.bay u) +
  (m x false*x.headA-m x true*x.headC)/2*(b d x true u-b d x false u)
def v (d : GInput p) (x : GPlan p) (cw : Bool) (u : ℝ) :=
  1/d.cruise + d.stopLoss*((x.bay u-1)/m x cw+1)/(x.bay u*x.spacing u)
def ride (d : GInput p) (x : GPlan p) (u : ℝ) :=
  (base d true u+base d false u)*v d x true u +
  (b d x true u+b d x false u)*(x.bay u*x.spacing u)*(v d x true u+v d x false u)/6
def rideGold (d : GInput p) (x : GPlan p) (u : ℝ) :=
  base d true u*v d x true u + base d false u*v d x true u +
  (b d x true u+b d x false u)*(x.bay u*x.spacing u/(3*d.cruise)+
    d.stopLoss/6*((x.bay u-1)/m x true+(x.bay u-1)/m x false+2))
def transfers (d : GInput p) (x : GPlan p) (u : ℝ) :=
  (2*x.bay u-1)/(2*(x.bay u)^2)*
  ((m x true-1)/m x true*density d true u+(m x false-1)/m x false*density d false u)
def labor (d : GInput p) (x : GPlan p) (u : ℝ) := v d x true u/x.headC + v d x false u/x.headA
def stops (x : GPlan p) (u : ℝ) := 1/x.spacing u
def finiteGold (d : GInput p) (x : GPlan p) :=
  F d (access d x) ∧ F d (waitGold d x) ∧ F d (rideGold d x) ∧ F d (transfers d x) ∧ F d (labor d x) ∧ F d (stops x)
def finiteNew (d : GInput p) (x : GPlan p) :=
  F d (access d x) ∧ F d (waitFix d x) ∧ F d (waitReturn d x) ∧ F d (ride d x) ∧ F d (transfers d x) ∧ F d (labor d x) ∧ F d (stops x)

def rangeOk (d : GInput p) (x : GPlan p) :=
  ((1 ≤ x.linesC) ∧ (x.linesC ≤ 4) ∧ (1 ≤ x.linesA) ∧ (x.linesA ≤ 4)) ∧
  ((0 < x.headC) ∧ (0 < x.headA) ∧ (x.headC ≥ (d.minHead + (if (x.linesC > 1) then d.stopLoss else 0))) ∧ (x.headA ≥ (d.minHead + (if (x.linesA > 1) then d.stopLoss else 0)))) ∧
  d.slowContinuous d.circumference x.spacing ∧ d.slowContinuous d.circumference x.bay ∧ good d x
def maxed (d : GInput p) (x : GPlan p) (y : Bool → ℝ) :=
  ∀ cw, (0 < y cw ∧ (∃ u, inside d u ∧ y cw = flow d x cw u) ∧
    (∀ u, inside d u → flow d x cw u ≤ y cw)) ∧ h x cw ≤ d.capacity / y cw
theorem goldShape (d : GInput p) (x : GPlan p) :
    (gold p).feasible d x ↔ rangeOk d x ∧ peak d x true ∧ peak d x false ∧ finiteGold d x := by
  simp only [gold,model,rangeOk,peak,finiteGold,F,access,waitGold,rideGold,transfers,labor,stops,v,
    density,P,Q,m,b,amount,triangle,low,high,flow,base,inside,good,Bool.false_eq_true,if_true,if_false,and_assoc]
  rfl


def picked (d : GInput p) (x : GPlan p) (y : Bool → ℝ) (cw : Bool) :=
  0 < y cw ∧ (∃ u, inside d u ∧ y cw = flow d x cw u) ∧ (∀ u, inside d u → flow d x cw u ≤ y cw)
theorem lowerEq (n : ℕ) : (n : ℝ) > 1 ↔ n > 1 := by exact_mod_cast Iff.rfl
theorem subShape (d : GInput p) (hd : (gold p).accepts d) (hm : measured d) (x : GPlan p) (y : Bool → ℝ) :
    (submitted p).feasible d (x,y) ↔ rangeOk d x ∧ simple d x ∧ maxed d x y ∧ finiteNew d x := by
  dsimp only [submitted]
  simp only [Fintype.sum_bool,wrapDemand d hd,amountEq,Bool.false_eq_true,if_true,if_false]
  simp only [← pow_two]
  change ((∀ cw, A d (P d cw) = A d (Q d cw) ∧ 0 ≤ A d (P d cw)) ∧
    ((∀ cw, (1 ≤ m x cw ∧ m x cw ≤ 4) ∧ 0 < h x cw) ∧ good d x ∧
      d.slowContinuous d.circumference x.spacing ∧ d.slowContinuous d.circumference x.bay) ∧
    simple d x ∧ (∀ cw, picked d x y cw) ∧
    (∀ cw, d.minHead + (if m x cw > 1 then d.stopLoss else 0) ≤ h x cw ∧ h x cw ≤ d.capacity / y cw) ∧ finiteNew d x) ↔ _
  have lc : (m x true > 1) = (x.linesC > 1) := propext (lowerEq _)
  have la : (m x false > 1) = (x.linesA > 1) := propext (lowerEq _)
  constructor
  · rintro ⟨_,⟨r,g,s,t⟩,u,maxima,minimum,fin⟩
    have c := minimum true
    have a := minimum false
    simp only [lc] at c
    simp only [la] at a
    have l : (1:ℝ) ≤ (x.linesC:ℝ) ∧ (x.linesC:ℝ) ≤ 4 := (r true).1
    have k : (1:ℝ) ≤ (x.linesA:ℝ) ∧ (x.linesA:ℝ) ≤ 4 := (r false).1
    exact ⟨⟨⟨by exact_mod_cast l.1,by exact_mod_cast l.2,by exact_mod_cast k.1,by exact_mod_cast k.2⟩,
      ⟨(r true).2,(r false).2,c.1,a.1⟩,s,t,g⟩,u,fun cw => ⟨maxima cw,(minimum cw).2⟩,fin⟩
  · rintro ⟨⟨⟨l₁,l₂,k₁,k₂⟩,⟨hc,ha,c,a⟩,s,t,g⟩,u,maxima,fin⟩
    refine ⟨hm.2.2,⟨?_,g,s,t⟩,u,fun cw => (maxima cw).1,?_,fin⟩
    · intro cw
      cases cw
      · exact ⟨show (1:ℝ) ≤ x.linesA ∧ (x.linesA:ℝ) ≤ 4 by exact_mod_cast And.intro k₁ k₂,ha⟩
      · exact ⟨show (1:ℝ) ≤ x.linesC ∧ (x.linesC:ℝ) ≤ 4 by exact_mod_cast And.intro l₁ l₂,hc⟩
    · intro cw; refine ⟨?_,(maxima cw).2⟩
      cases cw
      · simp only [la]; exact a
      · simp only [lc]; exact c


theorem rideEq (d : GInput p) (x : GPlan p) (g : good d x) :
    ride d x =ᵐ[volume.restrict (onRing d)] rideGold d x := by
  filter_upwards [ae_restrict_mem (show MeasurableSet (onRing d) from measurableSet_Ico)] with u hu
  have z := g u hu
  have nz := (mul_pos (zero_lt_one.trans_le z.2) z.1).ne'
  have one cw : x.bay u*x.spacing u*v d x cw u =
      x.bay u*x.spacing u*(1/d.cruise)+d.stopLoss*((x.bay u-1)/m x cw+1) := by
    rw [v,mul_add,mul_div_cancel₀ _ nz]
  unfold ride rideGold
  rw [mul_assoc (b d x true u+b d x false u),mul_add (x.bay u*x.spacing u),one,one]
  ring
theorem waitEq (d : GInput p) (x : GPlan p) :
    waitGold d x = (fun u => waitReturn d x u - waitFix d x u) := by
  funext u
  unfold waitGold waitReturn waitFix; ring
theorem combine (d : GInput p) (hm : measured d) (x : GPlan p)
    (f : F d (waitFix d x)) (r : F d (waitReturn d x)) :
    F d (waitGold d x) ∧ A d (waitGold d x) = A d (waitReturn d x) - A d (waitFix d x) := by
  rw [waitEq,hm.2.1,hm.1,hm.1,hm.1]
  exact ⟨((hm.2.1 _).mp r).sub ((hm.2.1 _).mp f),integral_sub ((hm.2.1 _).mp r) ((hm.2.1 _).mp f)⟩
theorem finiteEq (d : GInput p) (hm : measured d) (x : GPlan p) (g : good d x) :
    finiteNew d x ↔ finiteGold d x ∧ F d (waitFix d x) ∧ F d (waitReturn d x) := by
  have e : F d (ride d x) ↔ F d (rideGold d x) := by
    rw [hm.2.1,hm.2.1]
    exact integrable_congr (rideEq d x g)
  constructor
  · rintro ⟨ua,f,r,vv,w⟩
    exact ⟨⟨ua,(combine d hm x f r).1,e.mp vv,w⟩,f,r⟩
  · rintro ⟨⟨ua,_,vv,w⟩,f,r⟩
    exact ⟨ua,f,r,e.mpr vv,w⟩
theorem maxima (d : GInput p) (x : GPlan p) : (∃ y, maxed d x y) ↔ peak d x true ∧ peak d x false := by
  constructor
  · rintro ⟨y,g⟩
    have a (cw : Bool) : peak d x cw := by
      obtain ⟨⟨po,⟨u,i,eq⟩,ub⟩,lim⟩ := g cw
      rw [eq] at po lim
      exact ⟨u,i,po,fun v e => (ub v e).trans_eq eq,lim⟩
    exact ⟨a true,a false⟩
  · rintro ⟨⟨a,ai,ap,ag,ac⟩,⟨b,bi,bp,bg,bc⟩⟩
    refine ⟨fun cw => if cw then flow d x true a else flow d x false b,?_⟩
    intro cw; cases cw
    · exact ⟨⟨bp,⟨b,bi,rfl⟩,bg⟩,bc⟩
    · exact ⟨⟨ap,⟨a,ai,rfl⟩,ag⟩,ac⟩


def boarded (d : GInput p) (x : GPlan p) (cw : Bool) :=
  (2*m x cw-1)*h x cw*A d (P d cw)
def transfers0 (d : GInput p) (x : GPlan p) (cw : Bool) :=
  (m x cw-1)/m x cw*A d (P d cw)
def transferCost (d : GInput p) (x : GPlan p) :=
  d.transferPenalty*((transfers0 d x true + transfers0 d x false)-A d (transfers d x))
def busKm (d : GInput p) := d.kmRate*d.circumference
def frequency (x : GPlan p) := 1/x.headC + 1/x.headA
theorem goldCost (d : GInput p) (x : GPlan p) :
    (gold p).value d x = A d (access d x) + (boarded d x true+boarded d x false)/2 +
      A d (waitGold d x) + A d (rideGold d x) + transferCost d x +
      busKm d/d.timeValue*frequency x + d.hourRate/d.timeValue*A d (labor d x) +
      2*d.lineRate*d.circumference/d.timeValue + d.stopRate/d.timeValue*A d (stops x) := by rfl
theorem newCost (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p) (y : Bool → ℝ) :
    (submitted p).value d (x,y) = A d (access d x) + ((boarded d x true/2+boarded d x false/2)
      - A d (waitFix d x) + A d (waitReturn d x)) + A d (ride d x) + transferCost d x +
      (busKm d*frequency x + d.hourRate*A d (labor d x) +
      2*d.lineRate*d.circumference + d.stopRate*A d (stops x))/d.timeValue := by
  dsimp only [submitted]
  simp only [Fintype.sum_bool,wrapDemand d hd,amountEq,Bool.false_eq_true,if_true,if_false]
  simp only [← pow_two]
  rfl
theorem equalCost (d : GInput p) (hd : (gold p).accepts d) (hm : measured d) (x : GPlan p)
    (g : good d x) (f : F d (waitFix d x)) (r : F d (waitReturn d x)) (y : Bool → ℝ) :
    (gold p).value d x = (submitted p).value d (x,y) := by
  have rv : A d (ride d x) = A d (rideGold d x) := by
    rw [hm.1,hm.1]
    exact integral_congr_ae (rideEq d x g)
  rw [goldCost,newCost d hd,rv,(combine d hm x f r).2]
  ring


-- The statement defines each directional marginal pair to have the same
-- nonnegative total and counts the two waiting corrections separately.
def sevenDomain (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  {gold p with
    accepts := fun d => (gold p).accepts d ∧ measured d
    feasible := fun d x => (gold p).feasible d x ∧ bays d x ∧ F d (waitFix d x) ∧ F d (waitReturn d x)}
theorem fullClaim (p : GParam) : PlanGraph.Equivalent (sevenDomain p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · rintro d ⟨hd,hm⟩ x ⟨hx,bay,f,r⟩
    obtain ⟨ok,c,a,fin⟩ := (goldShape d x).mp hx
    have g := ok.2.2.2.2
    obtain ⟨y,peak⟩ := (maxima d x).mpr ⟨c,a⟩
    refine ⟨(x,y),?_,rfl,(equalCost d hd hm x g f r y).symm⟩
    exact (subShape d hd hm x y).mpr
      ⟨ok,(windowEq d hd x g).mpr bay,peak,(finiteEq d hm x g).mpr ⟨fin,f,r⟩⟩
  · rintro d ⟨hd,hm⟩ ⟨x,y⟩ h
    obtain ⟨ok,w,peak,fin⟩ := (subShape d hd hm x y).mp h
    have g := ok.2.2.2.2
    obtain ⟨c,a⟩ := (maxima d x).mp ⟨y,peak⟩
    obtain ⟨z,f,r⟩ := (finiteEq d hm x g).mp fin
    exact ⟨x,⟨(goldShape d x).mpr ⟨ok,c,a,z⟩,(windowEq d hd x g).mp w,f,r⟩,
      rfl,equalCost d hd hm x g f r y⟩
end
#print axioms BeyondCopies.measureCriterion
#print axioms wrapDemand
#print axioms windowEq
#print axioms goldShape
#print axioms subShape
#print axioms rideEq
#print axioms combine
#print axioms finiteEq
#print axioms maxima
#print axioms equalCost
#print axioms fullClaim

#check fullClaim

#check BeyondCopies.measureCriterion
#check wrapDemand
#check windowEq
#check goldShape
#check subShape
#check rideEq
#check combine
#check finiteEq
#check maxima
#check equalCost
#check fullClaim
