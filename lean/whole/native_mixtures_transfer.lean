import WholeReference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import NativeTransfer
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators Classical
namespace NativeMixtures
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
def chord (q r : A→ℝ) (x y : ℝ) :=
  (∃ a,q a≤x ∧ y<r a) ∨ ∃ a b,q a<q b ∧ q a≤x ∧ x≤q b ∧
    (q b-q a)*y < (q b-x)*r a+(x-q a)*r b
def mixed (q r : A→ℝ) (x y : ℝ) :=
  ∃ w : A→ℝ,(∀ a,0≤w a) ∧ (∑ a,w a)=1 ∧ (∑ a,w a*q a)≤x ∧ y<∑ a,w a*r a
def put (a : A) (m : ℝ) (k : A) := if k=a then m else 0
theorem putSum (a : A) (m : ℝ) : (∑ k,put a m k)=m := by simp [put]
theorem putValue (a : A) (m : ℝ) (f : A→ℝ) : (∑ k,put a m k*f k)=m*f a := by simp [put,ite_mul]
theorem toMix (q r : A→ℝ) (x y : ℝ) : chord q r x y → mixed q r x y := by
  rintro (⟨a,hq,hr⟩|⟨a,b,ab,lo,hi,better⟩)
  · refine ⟨put a 1,fun k=>by simp [put];split <;> norm_num,putSum _ _,?_,?_⟩
    · simpa only [putValue,one_mul] using hq
    · simpa only [putValue,one_mul] using hr
  · have den : 0<q b-q a := sub_pos.mpr ab
    let l:=(q b-x)/(q b-q a)
    let u:=(x-q a)/(q b-q a)
    have lu : l+u=1 := by dsimp [l,u];field_simp
    have weights (f : A→ℝ) : (∑ k,(put a l k+put b u k)*f k)=l*f a+u*f b := by
      simp only [add_mul,Finset.sum_add_distrib,putValue]
    refine ⟨fun k=>put a l k+put b u k,?_,?_,?_,?_⟩
    · intro k
      have sl : 0≤l := div_nonneg (sub_nonneg.mpr hi) den.le
      have su : 0≤u := div_nonneg (sub_nonneg.mpr lo) den.le
      apply add_nonneg
      · unfold put;split <;> first | assumption | exact le_rfl
      · unfold put;split <;> first | assumption | exact le_rfl
    · rw [Finset.sum_add_distrib,putSum,putSum,lu]
    · rw [weights]
      apply le_of_eq;dsimp [l,u];field_simp;ring
    · rw [weights];dsimp [l,u]
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,lt_div_iff den]
      linarith only [better]
theorem separator (q r : A→ℝ) (x y : ℝ) (reject : ¬chord q r x y) :
    ∃ s : ℝ,0≤s ∧ ∀ a,r a-y≤s*(q a-x) := by
  classical
  have low (a) (h : q a≤x) : r a≤y := le_of_not_gt (fun e=>reject (.inl ⟨a,h,e⟩))
  let points:=Finset.univ.filter (fun a=>x<q a)
  let slopes:=insert (0:ℝ) (points.image (fun a=>(r a-y)/(q a-x)))
  have nz : slopes.Nonempty := ⟨0,Finset.mem_insert_self ..⟩
  let s:=slopes.max' nz
  have high (v) (h : v∈slopes) : v≤s := Finset.le_max' _ _ h
  have sm : s∈slopes := Finset.max'_mem _ _
  refine ⟨s,high _ (Finset.mem_insert_self ..),?_⟩
  intro a
  rcases lt_trichotomy (q a) x with lt|eq|gt
  · rcases Finset.mem_insert.mp sm with z|hm
    · rw [z,zero_mul];linarith [low a lt.le]
    · obtain ⟨b,belongs,hb⟩:=Finset.mem_image.mp hm
      have above : x<q b := (Finset.mem_filter.mp belongs).2
      have line : (q b-x)*r a+(x-q a)*r b≤(q b-q a)*y :=
        le_of_not_gt (fun e=>reject (.inr ⟨a,b,lt.trans above,lt.le,above.le,e⟩))
      rw [←hb,div_mul_eq_mul_div,le_div_iff (sub_pos.mpr above)]
      nlinarith only [line]
  · rw [eq,sub_self,mul_zero]
    linarith [low a eq.le]
  · have hm : (r a-y)/(q a-x)∈slopes := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩))
    exact (div_le_iff (sub_pos.mpr gt)).mp (high _ hm)
theorem chordIff (q r : A→ℝ) (x y : ℝ) : chord q r x y ↔ mixed q r x y := by
  refine ⟨toMix q r x y,?_⟩
  rintro ⟨w,hw,one,cost,strict⟩
  by_contra h
  obtain ⟨s,s0,cap⟩:=separator q r x y h
  have each (a : A) : w a*r a≤w a*y + s*(w a*q a)-w a*(s*x) := by
    nlinarith only [mul_le_mul_of_nonneg_left (cap a) (hw a)]
  have sumLe (f g : A→ℝ) (H : ∀ a,f a≤g a) (t : Finset A) : t.sum f≤t.sum g := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t h ih => simp only [Finset.sum_insert h];exact add_le_add (H a) ih
  have avg := sumLe _ _ each Finset.univ
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,one,one_mul] at avg
  nlinarith only [avg,strict,mul_le_mul_of_nonneg_left cost s0]
end
end NativeMixtures
open BoundaryVariants
open scoped BigOperators Classical
namespace NativeMixtures
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]
def cheaper (q r : A→ℝ) (x y : ℝ) :=
  (∃ a,y≤r a ∧ q a<x) ∨ ∃ a b,r a<r b ∧ r a≤y ∧ y≤r b ∧
    (r b-y)*q a+(y-r a)*q b < (r b-r a)*x
theorem flipTest (q r : A→ℝ) (x y : ℝ) :
    cheaper q r x y ↔ chord (fun a=> -r a) (fun a=> -q a) (-y) (-x) := by
  constructor
  · rintro (⟨a,eq,lt⟩|⟨a,b,lo,hi,le,h⟩)
    · exact .inl ⟨a,neg_le_neg eq,neg_lt_neg lt⟩
    · exact .inr ⟨b,a,neg_lt_neg lo,neg_le_neg le,neg_le_neg hi,by dsimp;nlinarith only [h]⟩
  · rintro (⟨a,eq,lt⟩|⟨a,b,lo,hi,le,h⟩)
    · exact .inl ⟨a,by dsimp at eq;linarith,by dsimp at lt;linarith⟩
    · dsimp at *
      exact .inr ⟨b,a,by linarith,by linarith,by linarith,by nlinarith only [h]⟩
def keep {p} (d : Input p) (s : Offer p) :=
  ¬chord (probability d) (income d) (probability d s) (income d s) ∧
  ¬cheaper (probability d) (income d) (probability d s) (income d s)
theorem keepIff {p} (d : Input p) (s : Offer p) : keep d s ↔ nondominated d s := by
  unfold keep nondominated
  rw [flipTest,chordIff,chordIff]
  unfold mixed
  simp only [mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff,neg_lt_neg_iff]
  constructor
  · rintro ⟨h,k⟩ ⟨w,wn,tot,e|e⟩
    · exact h ⟨w,wn,tot,e⟩
    · exact k ⟨w,wn,tot,e.2,e.1⟩
  · intro h
    constructor
    · rintro ⟨w,wn,tot,le,lt⟩;exact h ⟨w,wn,tot,.inl ⟨le,lt⟩⟩
    · rintro ⟨w,wn,tot,le,lt⟩;exact h ⟨w,wn,tot,.inr ⟨lt,le⟩⟩
theorem sums {A : Type} [DecidableEq A] (l h : A→ℝ) (t : Finset A) (le : ∀ a∈t,l a≤h a) :
    t.sum l≤t.sum h := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact add_le_add (le a (by simp)) (ih (fun k hk=>le k (by simp [hk])))
theorem stats {p} (d : Input p) (hd : BoundaryVariants.accepts d) (F : ℝ) (cap : ∀ j,d.fare j≤F) (s : Offer p) :
    0≤probability d s ∧ probability d s≤1 ∧ 0≤income d s ∧ income d s≤F*probability d s := by
  have q:=sums (fun _=>0) (d.chance s) s (fun j _=>(hd.2.2.2.2.1 s j).1)
  have r:=sums (fun _=>0) (fun j=>d.chance s j*d.fare j) s (fun j _=>mul_nonneg (hd.2.2.2.2.1 s j).1 (hd.1 j))
  have c:=sums (fun j=>d.chance s j*d.fare j) (fun j=>F*d.chance s j) s
    (fun j _=>by dsimp;rw [mul_comm F]; exact mul_le_mul_of_nonneg_left (cap j) (hd.2.2.2.2.1 s j).1)
  have balance:=hd.2.2.2.2.2 s
  refine ⟨by simpa [probability] using q, by linarith [balance.1,balance.2],by simpa [income] using r,?_⟩
  simpa [income,probability,Finset.mul_sum] using c
theorem boundedMix (p q r a F before one bound : ℝ)
    (p0 : 0≤p) (p1 : p≤1) (q0 : 0≤q) (q1 : q≤1) (r0 : 0≤r) (r1 : r≤F*q)
    (b0 : 0≤before) (b1 : before≤bound) (o0 : 0≤one) (o1 : one+F≤bound) (e : a=p*(r-q*(before-one))+before) :
    0≤a ∧ a≤bound := by
  have pos:=mul_nonneg p0 q0
  have rest : 0≤1-p*q := by nlinarith only [mul_nonneg p0 (sub_nonneg.mpr q1),p1]
  constructor
  · nlinarith only [e,mul_nonneg rest b0,mul_nonneg pos o0,mul_nonneg p0 r0]
  · nlinarith only [e,mul_nonneg rest (sub_nonneg.mpr b1),mul_nonneg pos (sub_nonneg.mpr o1),
      mul_nonneg p0 (sub_nonneg.mpr r1)]
def bounds {p} (F : ℝ) (x : Raw p) := ∀ (t : Fin (p.periods+1)) (k : Fin (p.seats+1)),
    0≤x.revenue t k ∧ x.revenue t k≤F*(t.val:ℝ) ∧ x.revenue t k≤F*(k.val:ℝ)
theorem revenueBounds {p} (d : Input p) (hd : (WholeReference.model p).accepts d)
    (x : Raw p) (hx : (WholeReference.model p).feasible d x) (F : ℝ) (hf : 0≤F) (cap : ∀ j,d.fare j≤F) : bounds F x := by
  intro t
  induction t using Fin.induction with
  | zero =>
    intro k;cases k using Fin.cases with
    | zero => simp [hx.1]
    | succ k => simp [hx.2.2.1 k];positivity
  | succ t ih =>
    intro k;cases k using Fin.cases with
    | zero => simp [hx.2.1 t];positivity
    | succ k =>
      have a:=ih k.succ
      have b:=ih k.castSucc
      have tr:=hx.2.2.2 t k
      have st:=stats d hd.2 F cap (x.chosen t k)
      have eqn:=tr.2.1
      unfold offerValue at eqn
      have ft : F*(t.castSucc.val:ℝ)+F=F*(t.succ.val:ℝ) := by simp [Fin.val_succ,mul_add]
      have fk : F*(k.castSucc.val:ℝ)+F=F*(k.succ.val:ℝ) := by simp [Fin.val_succ,mul_add]
      have forT:=boundedMix _ _ _ _ _ _ _ (F*(t.succ.val:ℝ)) hd.2.2.2.1 hd.2.2.2.2.1 st.1 st.2.1 st.2.2.1 st.2.2.2 a.1
        (by linarith [a.2.1]) b.1 (by linarith [b.2.1]) eqn
      have forK:=boundedMix _ _ _ _ _ _ _ (F*(k.succ.val:ℝ)) hd.2.2.2.1 hd.2.2.2.2.1 st.1 st.2.1 st.2.2.1 st.2.2.2 a.1
        a.2.2 b.1 (by linarith [b.2.2]) eqn
      exact ⟨forT.1,forT.2,forK.2⟩
theorem emptyKept {p} (d : Input p) (hd : (WholeReference.model p).accepts d) : keep d ∅ := by
  let first : Fare p:=⟨0,hd.1⟩
  have cap (j : Fare p) : d.fare j≤d.fare first := hd.2.2.1 _ j (by exact Nat.zero_le _)
  apply (keepIff d _).mpr
  rintro ⟨w,wn,_,dom⟩
  let q:=∑ s,w s*probability d s
  let r:=∑ s,w s*income d s
  have qn : 0≤q := by
    have h:=sums (fun _=>0) (fun s=>w s*probability d s) Finset.univ
      (fun s _=>mul_nonneg (wn s) (stats d hd.2 (d.fare first) cap s).1)
    simpa [q] using h
  have rn : r≤d.fare first*q := by
    have h:=sums (fun s=>w s*income d s) (fun s=>w s*(d.fare first*probability d s)) Finset.univ
      (fun s _=>mul_le_mul_of_nonneg_left (stats d hd.2 (d.fare first) cap s).2.2.2 (wn s))
    simpa [q,r,Finset.mul_sum,mul_left_comm] using h
  change (q≤probability d ∅ ∧ income d ∅<r) ∨ (q<probability d ∅ ∧ income d ∅≤r) at dom
  simp only [probability,income,Finset.sum_empty] at dom
  rcases dom with ⟨h,rh⟩|⟨h,_⟩
  · have zero:=le_antisymm h qn
    rw [zero,mul_zero] at rn;exact (not_lt_of_ge rn) rh
  · exact (not_lt_of_ge qn) h
theorem orderedRevenue {p} (d : Input p) {a b : Offer p} (kb : keep d b)
    (le : probability d a≤probability d b) : income d a≤income d b := by
  exact le_of_not_gt (fun h=>kb.1 (.inl ⟨a,le,h⟩))
theorem supportData {p} (d : Input p) (hp : 0<p.products) (v : ℝ) :
    ∃ s : Offer p,s≠Finset.univ ∧ ∀ a : Offer p,a≠Finset.univ →
      income d a-v*probability d a≤income d s-v*probability d s := by
  classical
  let f (s : Offer p):=income d s-v*probability d s
  let proper:=Finset.univ.filter (fun s : Offer p=>s≠Finset.univ)
  have h : (∅:Offer p)≠Finset.univ := by
    intro eqn
    have mem : (⟨0,hp⟩ : Fare p)∈(∅ : Offer p) := eqn ▸ Finset.mem_univ _
    simp at mem
  have set0 : (∅ : Offer p)∈proper := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  let vals:=proper.image f
  have nz : vals.Nonempty := ⟨_,Finset.mem_image_of_mem _ set0⟩
  obtain ⟨s,hs,eqn⟩:=Finset.mem_image.mp (Finset.max'_mem vals nz)
  refine ⟨s,(Finset.mem_filter.mp hs).2,?_⟩
  intro a ha
  change f a≤f s
  rw [eqn]
  exact Finset.le_max' vals (f a) (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨Finset.mem_univ a,ha⟩))
theorem sortedChoices {p} (d : Input p) :
    ∃ e : Fin (Fintype.card {s : Offer p // keep d s}) ≃ {s : Offer p // keep d s},
    ∀ i j,i≤j → probability d (e i).val≤probability d (e j).val ∧ income d (e i).val≤income d (e j).val := by
  classical
  let B:={s : Offer p //keep d s}
  let key (a : B) : Lex (ℝ×Nat) := toLex (probability d a.val,((Fintype.equivFin B) a).val)
  have inj : Function.Injective key := by
    intro a b h;exact (Fintype.equivFin B).injective (Fin.ext (congrArg Prod.snd (toLex.injective h)))
  let set:=Finset.univ.image key
  have card : set.card=Fintype.card B := by simp [set,Finset.card_image_of_injective _ inj]
  let sorted:=set.orderIsoOfFin card
  let pos (a : B) := sorted.symm ⟨key a,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have pi : Function.Injective pos := fun _ _ h=>inj (congrArg Subtype.val (sorted.symm.injective h))
  let label:=Equiv.ofBijective pos ((Fintype.bijective_iff_injective_and_card pos).mpr ⟨pi,by simp⟩)
  refine ⟨label.symm,?_⟩
  intro i j le
  have mono : probability d (label.symm i).val ≤ probability d (label.symm j).val := by
    by_contra! h
    have lt : pos (label.symm j)<pos (label.symm i) := (sorted.symm.lt_iff_lt).mpr (Prod.Lex.left _ _ h)
    change label (label.symm j)<label (label.symm i) at lt
    simp only [label.apply_symm_apply] at lt
    exact (not_lt_of_ge le) lt
  exact ⟨mono,orderedRevenue d (label.symm j).property mono⟩
def rows {p} (d : Input p) (x : Raw p) :=
  x.revenue 0 0=0 ∧ (∀ t : Fin p.periods,x.revenue t.succ 0=0) ∧
  (∀ k : Fin p.seats,x.revenue 0 k.succ=0) ∧
  ∀ t k,let val := fun s=>x.revenue t.castSucc k.succ+
       d.arrival*(income d s-probability d s*(x.revenue t.castSucc k.succ-x.revenue t.castSucc k.castSucc))
       keep d (x.chosen t k) ∧ x.revenue t.succ k.succ=val (x.chosen t k) ∧
       ∀ s,keep d s → val s≤x.revenue t.succ k.succ
theorem rowsIff {p} (d : Input p) (x : Raw p) : rows d x ↔ (WholeReference.model p).feasible d x := by
  unfold rows WholeReference.model BoundaryVariants.model
  simp only [keepIff,offerValue,add_comm (x.revenue _ _)]
def candidate (p : BoundaryVariants.Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _=>BoundaryVariants.Raw p
  accepts := fun d=>(WholeReference.model p).accepts d ∧ keep d ∅ ∧
    ∃ v:ℝ,0<v ∧ ∃ s:Offer p,s≠Finset.univ ∧ ∀ a:Offer p,a≠Finset.univ →
      income d a-v*probability d a≤income d s-v*probability d s
  feasible := fun d x=>rows d x ∧ ∀ j : Fare p,j.val=0 → bounds (d.fare j) x
  observe := fun _ x=>x.chosen
  value := fun _ x=>x.revenue (Fin.last p.periods) (Fin.last p.seats)
  sense := .max
theorem wholeCertificate (p : Parameter) : ModelJudge.Equivalent (WholeReference.model p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (WholeReference.model p) (candidate p) (fun _ x=>x) (fun _ x=>x) rfl
  · intro d;exact ⟨fun h=>⟨h,emptyKept d h,1,by norm_num,supportData d h.1 1⟩,And.left⟩
  · intro d hd x hx
    refine ⟨⟨(rowsIff d x).mpr hx,?_⟩,rfl,rfl⟩
    intro j hj
    exact revenueBounds d hd x hx _ (hd.2.1 j) (fun k=>hd.2.2.1 _ _ (by change j.val≤k.val;omega))
  · intro d _ x hx;exact ⟨(rowsIff d x).mp hx.1,rfl,rfl⟩
#print axioms wholeCertificate
#print axioms chordIff
#print axioms flipTest
#print axioms emptyKept
#print axioms orderedRevenue
#print axioms revenueBounds
#print axioms supportData
#print axioms sortedChoices
end
end NativeMixtures
