import Submission
import PlanGraph
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open private bit recent costGraph past from WholeReference
open scoped BigOperators
namespace FuelPieces
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}


-- The manuscript specifies exactly these endpoint positions. Neither
-- convexity, zero fixed cost nor a zero first ordinate is used.
def endpoints (d : Input p) : Prop :=
  0 ≤ d.high ∧ ∀ t, d.breakMW t 0 = 0 ∧ d.high ≤ d.breakMW t (Fin.last (p.pieces t))

theorem mark (b : Bool) : (if b then 1 else 0 : ℝ) = bit b := rfl
theorem prior {α : Type} (a : α) (x : T p → α) (g : α → ℝ) (t : T p) (k : Nat) :
    (if t.val < k then g a else ∑ s : T p, if s.val + k = t.val then g (x s) else 0) =
      g (past a x t k) := by
  by_cases h : k ≤ t.val
  · let j : T p := ⟨t.val - k,lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
    have e (i : T p) : i.val + k = t.val ↔ i = j := by
      rw [← Fin.val_inj]
      change _ ↔ i.val = t.val-k
      omega
    rw [if_neg (not_lt.mpr h)]
    simp only [e,Finset.sum_ite_eq',Finset.mem_univ,if_true,past,dif_pos h]
  · rw [if_pos (not_le.mp h),past,dif_neg h]

theorem prevOn (a : Bool) (x : T p → Bool) (t : T p) :
    (if t.val = 0 then bit a else ∑ s : T p, if s.val + 1 = t.val then bit (x s) else 0) =
      bit (past a x t 1) := by simpa only [Nat.lt_one_iff] using prior a x bit t 1
theorem prevPower (a : ℝ) (x : T p → ℝ) (t : T p) :
    (if t.val = 0 then a else ∑ s : T p, if s.val + 1 = t.val then x s else 0) =
      past a x t 1 := by simpa only [Nat.lt_one_iff] using prior a x (fun z => z) t 1
theorem window (x : T p → Bool) (t : T p) (k : Nat) :
    (∑ s : T p, if t.val+1-k ≤ s.val ∧ s.val ≤ t.val then bit (x s) else 0) =
      recent x t k := by
  apply Finset.sum_congr rfl
  intro s _
  simp only [show (t.val+1-k ≤ s.val ∧ s.val ≤ t.val) ↔ (s.val ≤ t.val ∧ t.val < s.val+k) from by omega]

abbrev Piece (t : T p) := Fin (p.pieces t)
def curve (d : Input p) (t : T p) (x v : ℝ) (pick : Piece t → Bool) (q : Piece t → ℝ) : Prop :=
  (∑ k, bit (pick k)) = 1 ∧
  (∀ k, d.breakMW t k.castSucc * bit (pick k) ≤ q k ∧ q k ≤ d.breakMW t k.succ * bit (pick k)) ∧
  x = ∑ k, q k ∧
  v = ∑ k : Piece t, (d.breakCost t k.castSucc * bit (pick k) +
    ((d.breakCost t k.succ - d.breakCost t k.castSucc)/(d.breakMW t k.succ - d.breakMW t k.castSucc)) *
      (q k - d.breakMW t k.castSucc * bit (pick k)))

theorem onePiece (t : T p) (pick : Piece t → Bool) (hp : (∑ k, bit (pick k)) = 1) :
    ∃ k : Piece t, bit (pick k) = 1 ∧ ∀ i, i ≠ k → bit (pick i) = 0 := by
  have nn (k : Piece t) : 0 ≤ bit (pick k) := by unfold bit; split <;> norm_num
  have hit : ∃ k, pick k = true := by
    by_contra! h
    simp [bit,h] at hp
  obtain ⟨k,hk⟩ := hit
  have e : bit (pick k) = 1 := if_pos hk
  refine ⟨k,e,?_⟩
  intro i hi
  have h := Finset.sum_erase_add _ (fun j => bit (pick j)) (Finset.mem_univ k)
  dsimp only at h
  rw [e,hp] at h
  have s := Finset.single_le_sum (s := Finset.univ.erase k) (f := fun j => bit (pick j)) (fun j _ => nn j) (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  exact le_antisymm (s.trans (by linarith)) (nn i)

theorem interpolate (a b c e x : ℝ) (lt : a < b) :
    x = (1-(x-a)/(b-a))*a+((x-a)/(b-a))*b ∧
    c + (e-c)/(b-a)*(x-a) = (1-(x-a)/(b-a))*c+((x-a)/(b-a))*e := by
  have ne := sub_ne_zero.mpr lt.ne'
  constructor <;> field_simp <;> ring

theorem project (d : Input p) (ok : (model p).accepts d) (t : T p) (x v : ℝ)
    (pick : Piece t → Bool) (q : Piece t → ℝ) (h : curve d t x v pick q) :
    costGraph d t x v := by
  rcases h with ⟨one,box,xx,vv⟩
  obtain ⟨k,hk,miss⟩ := onePiece t pick one
  have atZero (i : Piece t) (ne : i ≠ k) : q i = 0 := by
    have h := box i
    simp only [miss i ne,mul_zero] at h
    exact le_antisymm h.2 h.1
  rw [Finset.sum_eq_single k (fun i _ hi => atZero i hi) (by simp)] at xx
  rw [Finset.sum_eq_single k (by intro i _ hi; simp [atZero i hi,miss i hi]) (by simp)] at vv
  have b := box k
  simp only [hk,mul_one,←xx] at b vv
  have lt := (ok.2 t).2 k
  refine ⟨k,(x-d.breakMW t k.castSucc)/(d.breakMW t k.succ-d.breakMW t k.castSucc),
    Or.inr (div_nonneg (sub_nonneg.mpr b.1) (sub_nonneg.mpr lt.le)),
    Or.inr ((div_le_one (sub_pos.mpr lt)).mpr (sub_le_sub_right b.2 _)),?_⟩
  rw [vv]
  exact interpolate _ _ _ _ _ lt

theorem embed (d : Input p) (ok : (model p).accepts d) (de : endpoints d) (t : T p)
    (x v : ℝ) (lo : 0 ≤ x) (hi : x ≤ d.high) (h : costGraph d t x v) :
    ∃ pick q, curve d t x v pick q ∧ ∀ i, 0 ≤ q i := by
  rcases h with ⟨k,u,lu,hu,eq,val⟩
  have lt := (ok.2 t).2 k
  have loK : d.breakMW t k.castSucc ≤ x := by
    rcases lu with zero|nn
    · rw [show k.castSucc = 0 from by apply Fin.ext; exact zero,(de.2 t).1]
      exact lo
    · nlinarith
  have hiK : x ≤ d.breakMW t k.succ := by
    rcases hu with last|le
    · rw [show k.succ = Fin.last _ from by apply Fin.ext; exact last]
      exact hi.trans (de.2 t).2
    · nlinarith
  let pick := fun i : Piece t => decide (i = k)
  let q := fun i : Piece t => if i = k then x else (0:ℝ)
  refine ⟨pick,q,⟨?_,?_,?_,?_⟩,?_⟩
  · simp [pick,bit]
  · intro i; by_cases e : i = k
    · simpa [e,pick,bit,q] using And.intro loK hiK
    · simp [pick,bit,q,e]
  · simp [q]
  · rw [Finset.sum_eq_single k (by intro i _ hi; simp [pick,bit,q,hi]) (by simp)]
    simp only [pick,q,bit,decide_eq_true_eq,if_true,mul_one]
    have du : (x-d.breakMW t k.castSucc)/(d.breakMW t k.succ-d.breakMW t k.castSucc) = u := by
      apply (div_eq_iff (sub_ne_zero.mpr lt.ne')).mpr
      rw [eq]
      ring
    rw [(interpolate _ _ _ _ _ lt).2,du,val]
  · intro i; simp only [q]; split
    · exact lo
    · exact le_rfl

def record (d : Input p) (r : (submitted p).Raw d) : Raw p :=
  ⟨r.1,fun t => d.length * (r.2 t).2.2⟩
theorem price (d : Input p) (r : (submitted p).Raw d) :
    (submitted p).value d r = (model p).value d (record d r) := by
  dsimp only [submitted,model,record]
  simp only [mark,prevOn]

theorem forward (d : Input p) (ok : (model p).accepts d) (r : (submitted p).Raw d)
    (h : (submitted p).feasible d r) : (model p).feasible d (record d r) := by
  dsimp only [submitted] at h
  simp only [mark,prevOn,window,prior] at h
  simp only [prevPower] at h
  rcases h with ⟨domain,qn,ub,up,dn,box,ramp,fuel,one,b,xx,val⟩
  refine ⟨fuel,?_⟩
  intro t
  refine ⟨up t,dn t,ub t,(box t).1,(box t).2,(ramp t).1,(ramp t).2,(domain t).1,
    mul_nonneg ok.1.le (domain t).2,(r.2 t).2.2,?_,rfl⟩
  exact project d ok t _ _ (r.2 t).1 (r.2 t).2.1 ⟨one t,b t,xx t,val t⟩

theorem backward (d : Input p) (ok : (model p).accepts d) (de : endpoints d)
    (x : Raw p) (h : (model p).feasible d x) :
    ∃ r, (submitted p).feasible d r ∧ record d r = x := by
  have all (t : T p) :
      ∃ pick q v, curve d t (x.output t) v pick q ∧ (∀ i, 0 ≤ q i) ∧
        0 ≤ v ∧ x.productionCost t = d.length * v := by
    rcases h.2 t with ⟨_,_,_,_,cap,_,_,lo,vn,v,curve,eq⟩
    have hi : x.output t ≤ d.high := by
      cases a : x.online t
      · simp only [a,bit,Bool.false_eq_true,if_false,mul_zero] at cap
        exact cap.trans de.1
      · simpa [a,bit] using cap
    obtain ⟨pick,q,enc,sign⟩ := embed d ok de t _ _ lo hi curve
    rw [eq] at vn
    exact ⟨pick,q,v,enc,sign,nonneg_of_mul_nonneg_right vn ok.1,eq⟩
  choose pick q v e using all
  refine ⟨(x.toDecision,fun t => (pick t,q t,v t)),?_,?_⟩
  · dsimp only [submitted]
    simp only [mark,prevOn,window,prior]
    simp only [prevPower]
    refine ⟨fun t => ⟨(h.2 t).2.2.2.2.2.2.2.1,(e t).2.2.1⟩,fun t => (e t).2.1,
      fun t => (h.2 t).2.2.1,fun t => (h.2 t).1,fun t => (h.2 t).2.1,
      fun t => ⟨(h.2 t).2.2.2.1,(h.2 t).2.2.2.2.1⟩,
      fun t => ⟨(h.2 t).2.2.2.2.2.1,(h.2 t).2.2.2.2.2.2.1⟩,
      h.1,fun t => (e t).1.1,fun t => (e t).1.2.1,fun t => (e t).1.2.2.1,fun t => (e t).1.2.2.2⟩
  · have ev : (fun t => d.length * v t) = x.productionCost :=
      funext fun t => (e t).2.2.2.symm
    dsimp only [record]; rw [ev]

def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with accepts := fun d => (model p).accepts d ∧ endpoints d}
abbrev candGraph (p : Parameter) := submitted p
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    obtain ⟨r,h,e⟩ := backward d ok.1 ok.2 x hx
    subst x
    exact ⟨r,h,rfl,price d r⟩
  · intro d ok r hr
    exact ⟨record d r,forward d ok.1 r hr,rfl,(price d r).symm⟩
theorem pointwise (d : Input p) (ok : (model p).accepts d) (de : endpoints d)
    (x : Plan p) (v : Value p) :
    Reachable (model p) d x v ↔ Reachable (submitted p) d x v :=
  (operational p).2 d ⟨ok,de⟩ x v

abbrev exampleP : Parameter := ⟨1,fun _ => 1⟩
def exampleD : Input exampleP := ⟨false,0,1,1,1,2,2,2,2,1,0,0,fun _ => 0,fun _ => 0,
  fun _ k => (k.val : ℝ) + 1, fun _ _ => 0⟩
def exampleX : Raw exampleP := ⟨⟨fun _ => false,fun _ => false,fun _ => 0⟩,fun _ => 0⟩
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine refOnly (a := model exampleP) (b := submitted exampleP)
    exampleD exampleX ?_ ?_ ?_ (h exampleP)
  · norm_num [model,exampleD,exampleP,T,Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · dsimp only [model]
    constructor
    · norm_num [exampleD,exampleX]
    · intro i
      rw [Subsingleton.elim i 0]
      norm_num [exampleX,exampleD,T,exampleP,bit,past,recent,costGraph,Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
      refine ⟨-1,?_⟩
      norm_num
  · rintro ⟨y,hy,hp,_⟩
    rcases y with ⟨z,m⟩
    change z = exampleX.toDecision at hp
    subst z
    obtain ⟨_,_,_,_,_,_,_,_,pick,box,out,_⟩ := hy
    specialize pick 0
    specialize box 0 0
    specialize out 0
    norm_num [exampleX,exampleD,exampleP,T,Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero] at pick box out
    cases e : (m 0).1 0 <;> norm_num [Finset.filter_singleton,e,← out] at box pick
end
end FuelPieces
#print axioms FuelPieces.prior
#print axioms FuelPieces.window
#print axioms FuelPieces.onePiece
#print axioms FuelPieces.interpolate
#print axioms FuelPieces.project
#print axioms FuelPieces.embed
#print axioms FuelPieces.price
#print axioms FuelPieces.forward
#print axioms FuelPieces.backward
#print axioms FuelPieces.operational
#print axioms FuelPieces.pointwise
#print axioms FuelPieces.separation
