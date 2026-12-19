import WholeReference
import NativeTransfer
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
namespace NativeAssortment
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

structure Numeric (p : Parameter) where
  picked : ProdId p → ℝ
  level : (n : Nest p) → Piece n → ℝ
  w : ℝ
  xt : ProdId p → ℝ
  yt : (n : Nest p) → Piece n → ℝ
  zt : (n : Nest p) → Piece n → ℝ
  st : ProdId p → (n : Nest p) → Piece n → ℝ

def number (b : Bool) : ℝ := if b then 1 else 0
def flag (v : ℝ) : Bool := decide (v = 1)
@[simp] theorem number_binary (b : Bool) : number b=0 ∨ number b=1 := by cases b <;> simp [number]
@[simp] theorem flag_number (b : Bool) : flag (number b)=b := by cases b <;> norm_num [flag,number]
theorem number_flag (v : ℝ) (h : v=0 ∨ v=1) : number (flag v)=v := by rcases h with rfl|rfl <;> norm_num [flag,number]
def encode {p} (r : Raw p) : Numeric p :=
  ⟨fun i => number (r.picked i), fun n k => number (r.level n k), r.w,r.xt,r.yt,r.zt,r.st⟩
def decode {p} (x : Numeric p) : Raw p :=
  ⟨fun i => flag (x.picked i),fun n k => flag (x.level n k), x.w,x.xt,x.yt,x.zt,x.st⟩

-- INSERT COMPILED ROWS

def candidate (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Numeric p
  accepts := accepts p
  feasible := feasible p
  observe := fun _ x => (decode x).picked
  value := value p
  sense := -- INSERT SENSE

theorem decode_encode {p : Parameter} (r : Raw p) : decode (encode r)=r := by
  cases r; simp [decode,encode]

theorem encode_decode {p : Parameter} (d : Input p) (x : Numeric p) (hx : feasible p d x) :
    encode (decode x)=x := by
  have bin1 : ∀ i, x.picked i=0 ∨ x.picked i=1 := by
    unfold feasible at hx
    repeat' rcases hx with ⟨h,hx⟩
    assumption
  have bin2 : ∀ n k, x.level n k=0 ∨ x.level n k=1 := by
    unfold feasible at hx
    repeat' rcases hx with ⟨h,hx⟩
    assumption
  cases x
  simp only [decode,encode,Numeric.mk.injEq, eq_self, and_true, true_and]
  exact ⟨funext (fun i => number_flag _ (bin1 i)),funext (fun n => funext (fun k => number_flag _ (bin2 n k)))⟩

theorem packLevels {m : Nat} (y z : Fin m → ℝ) :
  (∀ k j : Fin m, j.val=k.val+1 → y j≤y k ∧ y k≤z k ∧ (j.val+1<m → z j≤y k)) ↔
    (∀ k j : Fin m, j.val=k.val+1 → y j≤y k) ∧
    (∀ k : Fin m, (∃ j : Fin m, j.val=k.val+1) → y k≤z k) ∧
    (∀ k j : Fin m, j.val=k.val+1 ∧ (∃ a : Fin m, a.val=j.val+1) → z j≤y k) := by
  constructor
  · intro h
    refine ⟨fun k j e => (h k j e).1, ?_, ?_⟩
    · rintro k ⟨j,e⟩; exact (h k j e).2.1
    · rintro k j ⟨e,a,ea⟩
      exact (h k j e).2.2 (ea ▸ a.isLt)
  · rintro ⟨h1,h2,h3⟩ k j e
    exact ⟨h1 k j e, h2 k ⟨j,e⟩, fun hj => h3 k j ⟨e,⟨⟨_,hj⟩,rfl⟩⟩⟩

def denom {p} (d : Input p) : ℝ := d.c+∑ n, ∑ k, d.d n k
theorem domainIff {p} (d : Input p) : (model p).accepts d ↔ accepts p d := Iff.rfl
theorem definedOnDomain {p} (d : Input p) (h : (model p).accepts d) : defined p d := by
  change 0<d.c ∧ denom d ≠ 0 ∧ _ at h
  unfold defined
  exact ⟨h.2.1,ne_of_gt h.1⟩

def scale (w u : ℝ) (b : Bool) (z : ℝ) : Prop :=
  w - u*(1-number b) ≤ z ∧ z≤w ∧ 0≤z ∧ z≤u*number b

def referenceRows {p} (d : Input p) (x : Raw p) : Prop :=
    1 / denom d ≤ x.w ∧ x.w ≤ 1 / d.c ∧
    d.c*x.w + (∑ n, ∑ k, d.d n k*x.zt n k) = 1 ∧
    (∀ n, d.outside n*x.w + (∑ i, if d.included i n then d.alpha i n*d.utility i*x.xt i else 0) =
      d.lower n*x.w + ∑ k, d.delta n k*x.zt n k) ∧
    (∀ n (k j : Piece n), j.val = k.val+1 →
      x.yt n j ≤ x.yt n k ∧ x.yt n k ≤ x.zt n k ∧
      (j.val+1 < p.pieces n → x.zt n j ≤ x.yt n k)) ∧
    (∀ i n k, x.st i n k ≤ x.xt i ∧ x.st i n k ≤ x.zt n k ∧
      x.xt i + x.zt n k - x.w ≤ x.st i n k ∧ 0 ≤ x.st i n k ∧ x.st i n k ≤ x.w) ∧
    (∀ r, (∑ i, d.weight r i*x.xt i) ≤ d.bound r*x.w) ∧
    (∀ i, scale x.w (1/d.c) (x.picked i) (x.xt i)) ∧
    (∀ n k, scale x.w (1/d.c) (x.level n k) (x.yt n k) ∧ 0 ≤ x.zt n k ∧ x.zt n k ≤ x.w)

theorem transferRows {p} (d : Input p) (r : Raw p) : (model p).feasible d r ↔ feasible p d (encode r) := by
  change referenceRows d r ↔ _
  constructor
  · rintro ⟨lo,hi,nrm,grp,lev,st,res,xs,ys⟩
    have levels (n : Nest p) := (packLevels (r.yt n) (r.zt n)).mp (lev n)
    unfold feasible
    exact ⟨⟨lo,hi⟩, fun i => number_binary _, fun n k => number_binary _,
      fun i => (xs i).2.2.1, fun i => (xs i).2.1, fun i => (xs i).2.2.2, fun i => (xs i).1,
      fun n k => (ys n k).1.2.2.1, fun n k => (ys n k).1.2.1, fun n k => (ys n k).1.2.2.2, fun n k => (ys n k).1.1,
      fun n k => (ys n k).2, fun i n k => (st i n k).2.2.2, nrm, grp,
      fun n => (levels n).1, fun n => (levels n).2.1, fun n => (levels n).2.2,
      fun i n k => (st i n k).1, fun i n k => (st i n k).2.1, fun i n k => (st i n k).2.2.1, res⟩
  · rintro ⟨⟨lo,hi⟩,_,_,xn,xw,xu,xl,yn,yw,yu,yl,zb,sb,nrm,grp,la,lb,lc,sa,sd,sl,res⟩
    exact ⟨lo,hi,nrm,grp,fun n => (packLevels (r.yt n) (r.zt n)).mpr ⟨la n,lb n,lc n⟩,
      fun i n k => ⟨sa i n k,sd i n k,sl i n k,sb i n k⟩,res,
      fun i => ⟨xl i,xw i,xn i,xu i⟩,fun n k => ⟨⟨yl n k,yw n k,yn n k,yu n k⟩,zb n k⟩⟩

theorem transferredValue {p} (d : Input p) (r : Raw p) : value p d (encode r) = (model p).value d r := rfl

theorem wholeCertificate (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun _ (r : Raw p) => encode r) (fun _ (x : Numeric p) => decode x) rfl domainIff
  · intro d hd r hr
    exact ⟨(transferRows d r).mp hr,congrArg Raw.picked (decode_encode r),transferredValue d r⟩
  · intro d hd x hx
    have eqv := encode_decode d x hx
    refine ⟨(transferRows d (decode x)).mpr (eqv.symm ▸ hx),rfl,?_⟩
    exact (transferredValue d (decode x)).symm.trans (congrArg (value p d) eqv)

#print axioms wholeCertificate
#print axioms definedOnDomain
end
end NativeAssortment
