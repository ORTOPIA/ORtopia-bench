import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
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
-- import Mathlib.Analysis.SpecialFunctions.Exponential
-- import Mathlib.Analysis.SpecialFunctions.Pow.Real
-- import Mathlib.Topology.Algebra.Order.Compact
-- import Mathlib.Tactic.FieldSimp
-- import Mathlib.Tactic.Positivity
open WholeReference Set Filter
open scoped BigOperators
namespace Water
set_option maxHeartbeats 1400000
theorem expEq (z : ℝ) : expReal z = Real.exp z := by
  let f : ℕ → ℝ := fun k => |z|^k/(k.factorial:ℝ)
  have hs : HasSum f (Real.exp |z|) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  have nn (k : ℕ) : 0 ≤ f k := div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)
  have mm : Monotone (fun n => ∑ k in Finset.range n, f k) :=
    fun a b h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun k _ _ => nn k)
  have e : sSup (Set.range fun n => ∑ k in Finset.range n, f k) = Real.exp |z| :=
    tendsto_nhds_unique (tendsto_atTop_ciSup mm
      ⟨Real.exp |z|,fun _ ⟨n,h⟩ => h ▸ (le_of_tendsto_of_tendsto tendsto_const_nhds hs.tendsto_sum_nat ((eventually_ge_atTop n).mono (fun _ he => mm he)))⟩)
      hs.tendsto_sum_nat
  unfold expReal
  dsimp only [f] at e
  rw [e]
  split <;> rename_i h
  · rw [abs_of_neg h,Real.exp_neg,inv_inv]
  · rw [abs_of_nonneg (le_of_not_gt h)]
theorem powEq (x y : ℝ) (h : 0 ≤ x) : power x y = Real.rpow x y := by
  unfold power
  rcases h.eq_or_lt with e|e
  · subst x
    by_cases u : y=0
    · simp [u]
    · simp [u, Real.zero_rpow u]
  have l : sSup {v : ℝ | expReal v ≤ x} = Real.log x := by
    apply IsGreatest.csSup_eq
    exact ⟨by simp [expEq,Real.exp_log e],fun v hv =>
      (Real.exp_le_exp.mp (by rw [Real.exp_log e,←expEq];exact hv))⟩
  rw [if_neg e.ne',l,expEq,mul_comm]
  exact (Real.rpow_def_of_pos e _).symm

open MeasureTheory intervalIntegral
def rem (n : ℕ) (x : ℝ) := x^(4*n) / (1+x^2)
theorem pi4 : quarterPi = Real.pi / 4 := by
  let s (n : ℕ) := ∑ k in Finset.range n,((1:ℝ)/(4*k+1)-1/(4*k+3))
  let R (n : ℕ) := ∫ x in (0:ℝ)..1, rem n x
  have ip (m : ℕ) : IntervalIntegrable (fun x : ℝ => x^m) MeasureTheory.volume 0 1 :=
    (continuous_id.pow m).intervalIntegrable _ _
  have ir (n) : IntervalIntegrable (rem n) MeasureTheory.volume 0 1 :=
    ((continuous_id.pow _).div (continuous_const.add (continuous_id.pow 2))
      (by intro x;change (1:ℝ)+x^2 ≠ 0;positivity)).intervalIntegrable _ _
  have pw (m : ℕ) : (∫ x in (0:ℝ)..1,x^m) = 1/((m:ℝ)+1) := by simp [integral_pow]
  have ident (n) : Real.pi/4 - s n = R n := by
    induction n with
    | zero =>
      simp [s,R,rem,integral_one_div_one_add_sq,Real.arctan_one]
    | succ n ih =>
      have e : rem n = fun x => (x^(4*n)-x^(4*n+2)) + rem (n+1) x := by
        funext x
        unfold rem
        rw [Nat.mul_add,mul_one,pow_add,pow_add]
        field_simp [show (1:ℝ)+x^2 ≠ 0 by positivity]
        ring
      have g : R n = (1/(4*(n:ℝ)+1)-1/(4*(n:ℝ)+3))+R (n+1) := by
        dsimp only [R];rw [e,intervalIntegral.integral_add ((ip _).sub (ip _)) (ir _),
          intervalIntegral.integral_sub (ip _) (ip _),pw,pw]
        push_cast
        ring_nf
      have ss : s (n+1)=s n+(1/(4*(n:ℝ)+1)-1/(4*(n:ℝ)+3)) := Finset.sum_range_succ _ _
      rw [ss,←sub_sub,ih,g];ring
  have upper : ∀ t ∈ Set.range s,t ≤ Real.pi/4 := by
    rintro _ ⟨n,rfl⟩
    apply sub_nonneg.mp;rw [ident];apply intervalIntegral.integral_nonneg zero_le_one
    exact fun x hx => div_nonneg (pow_nonneg hx.1 _) (by positivity)
  change sSup (Set.range s) = _
  apply le_antisymm (csSup_le (Set.range_nonempty _) upper)
  by_contra! h
  let Δ := Real.pi/4-sSup (Set.range s)
  have u : 0<Δ := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (1/Δ)
  have err : R n ≤ 1/(4*(n:ℝ)+1) := by
    have a := integral_mono_on zero_le_one (ir n) (ip (4*n)) (by
      intro x hx
      exact div_le_self (pow_nonneg hx.1 _) (le_add_of_nonneg_right (sq_nonneg x)))
    rw [pw] at a
    push_cast at a
    exact a
  have lo : Δ ≤ R n := by
    rw [← ident]
    exact sub_le_sub_left (le_csSup ⟨_,upper⟩ (Set.mem_range_self n)) _
  have nn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have w := (div_lt_iff u).mp hn
  have a := (le_div_iff (by positivity : 0 < 4*(n:ℝ)+1)).mp (lo.trans err)
  nlinarith
variable {p : GParam} (d : GInput p) (x : Decision p)
theorem connector {I : Type} [Fintype I] (a b : I → Prop) [DecidablePred a] [DecidablePred b]
    (f : I → ℝ) :
    let n := (Finset.univ.filter a).card
    let m := (Finset.univ.filter b).card
    let A := ∑ i,if a i then f i else 0
    let B := ∑ i,if b i then f i else 0
    (∑ i,((if a i then (1:ℝ) else 0)+(if b i then (1:ℝ) else 0))) = (n:ℝ)+m ∧
    (∑ i,((if b i then f i else 0)+(if a i then 1-f i else 0))) = B + n - A ∧
    ((n+m=2 → B + n - A=1) ↔
     (n=1 → m=1 → B-A=0) ∧ (((n=2 ∧ m=0) ∨ (n=0 ∧ m=2)) → B+A=1)) := by
  intro n m A B
  have card (w : I → Prop) [DecidablePred w] :
     (∑ i,if w i then (1:ℝ) else 0) = ((Finset.univ.filter w).card:ℝ) := by
    rw [←Finset.sum_filter];simp
  have az (h : n=0) : A=0 := by
    have v := Finset.card_eq_zero.mp h
    dsimp only [A];rw [←Finset.sum_filter,v];simp
  have bz (h : m=0) : B=0 := by
    have v := Finset.card_eq_zero.mp h
    dsimp only [B];rw [←Finset.sum_filter,v];simp
  refine ⟨by rw [Finset.sum_add_distrib,card,card],?_,?_⟩
  · rw [Finset.sum_add_distrib]
    have g (i : I) : (if a i then 1-f i else 0) =
        (if a i then (1:ℝ) else 0)-(if a i then f i else 0) := by split <;> simp
    simp only [g,Finset.sum_sub_distrib,card,←add_sub_assoc]
  · constructor
    · intro h
      constructor
      · intro x y;have z := h (by omega);rw [x,Nat.cast_one] at z;linarith
      · rintro (⟨x,y⟩|⟨x,y⟩)
        · have z := h (by omega);rw [x,Nat.cast_ofNat,bz y] at z;linarith [bz y]
        · have z := h (by omega);rw [x,Nat.cast_zero,az x] at z;linarith [az x]
    · rintro ⟨u,v⟩ e
      have q : n=1 ∧ m=1 ∨ n=2 ∧ m=0 ∨ n=0 ∧ m=2 := by omega
      rcases q with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
      · rw [x,Nat.cast_one];linarith [u x y]
      · rw [x,Nat.cast_ofNat];linarith [bz y,v (Or.inl ⟨x,y⟩)]
      · rw [x,Nat.cast_zero];linarith [az x,v (Or.inr ⟨x,y⟩)]
theorem vol (i : Node p) (t : Date p) :
    Real.pi / 4 * (d.diameter i*d.diameter i)*(x.head i t-d.bottom i t) =
      WholeReference.volume d x.toPlan i t := by rw [WholeReference.volume,pi4,pow_two]
theorem adj {n : ℕ} (f : Fin (n+2) → Bool) (i : Fin (n+2)) :
    (∑ j,if j.val>0 ∧ (j=i ∨ j.val=i.val+1) then bit (f j) else 0) =
     bit (if i.val>0 then f i else false) +
     ∑ j,if i.val+1=j.val then bit (if j.val>0 then f j else false) else 0 := by
  have point (j : Fin (n+2)) :
     (if j.val>0 ∧ (j=i ∨ j.val=i.val+1) then bit (f j) else 0) =
     (if j=i then bit (if j.val>0 then f j else false) else 0) +
     (if i.val+1=j.val then bit (if j.val>0 then f j else false) else 0) := by
    by_cases e : j=i
    · subst j;by_cases h : i.val>0 <;> simp [h,bit]
    · by_cases h : j.val = i.val+1
      · have z : 0 < j.val := by omega
        simp [h,e,z]
      · simp [h,e,Ne.symm h]
  simp [point,Finset.sum_add_distrib]
abbrev Y (p : GParam) :=
 GPlan p × (Link p → Time p → Bool) × (Link p → Time p → ℝ) × (Link p → Time p → Bool → ℝ) ×
 (Link p → Time p → Bool → ℕ → ℝ) × (Link p → Time p → Bool → ℕ → Bool) ×
 (Link p → Time p → Bool) × (Link p → Time p → Bool)
def encode : Y p :=
  (x.toPlan,x.direction,x.gain,x.drop,
    fun e t s i => if h : i < p.extraPoints e t s+2 then x.part e t s ⟨i,h⟩ else 0,
    fun e t s i => if h : i < p.extraPoints e t s+2 then x.segment e t s ⟨i,h⟩ else false,x.start,x.stop)
def decode (y : Y p) : Decision p :=
  ⟨y.1,y.2.1,y.2.2.2.2.2.2.1,y.2.2.2.2.2.2.2,y.2.2.2.1,y.2.2.1,
    fun e t s i => y.2.2.2.2.1 e t s i.val,fun e t s i => y.2.2.2.2.2.1 e t s i.val⟩
def mask : Decision p := {x with segment := fun e t s i => if i.val>0 then x.segment e t s i else false}
theorem re : decode (encode x) = x := by
  have h (e : Link p) (t : Time p) (s : Dir) (i : Point e t s) : i.val < p.extraPoints e t s+2 := i.isLt
  simp only [decode,encode,dif_pos (h _ _ _ _),Fin.eta]
def df (q : ℝ) (s : Dir) := if s then max q 0 else max (-q) 0
theorem dfEq (q : ℝ) (s : Dir) : dirFlow q s = df q s := by cases s <;> simp [df,dirFlow,max_comm]
def z (e : Link p) (t : Time p) (s : Dir) := if d.link e = .pump then bit (x.running e t) else dirFlag (x.direction e t) s
def enabled (e : Link p) (s : Dir) := (d.link e = .pipe ∨ d.link e = .pump ∧ s=true)
def common (e : Link p) (t : Time p) (s : Dir) :=
  (∀ i,0 ≤ x.part e t s i ∧ x.part e t s i ≤ 1) ∧ (∑ i,x.part e t s i) = z d x e t s ∧
  (∑ i : Point e t s,if i.val>0 then bit (x.segment e t s i) else 0) = z d x e t s ∧
    df (x.flow e t) s = ∑ i,d.point e t s i*x.part e t s i
def neighbor (e : Link p) (t : Time p) (s : Dir) (i : Point e t s) :=
  x.part e t s i ≤ ∑ j : Point e t s,if j.val>0 ∧ (j=i ∨ j.val=i.val+1) then bit (x.segment e t s j) else 0
def high (e : Link p) (t : Time p) (s : Dir) :=
   x.drop e t s/d.length e ≤ d.resistance e * ∑ i,x.part e t s i * Real.rpow (d.point e t s i) (1852/1000)
def low (e : Link p) (t : Time p) (s : Dir) (i : Point e t s) :=
   let a : ℝ := 1852/1000
   let b := d.point e t s i
   d.resistance e * (Real.rpow b a * z d x e t s + a * Real.rpow b (a-1) * (df (x.flow e t) s - b*z d x e t s)) ≤ x.drop e t s / d.length e
def floorP (e : Link p) (t : Time p) (s : Dir) :=
   (∑ i,(d.pumpA e+d.pumpB e*Real.rpow (d.point e t s i) (d.pumpC e))*x.part e t s i) ≤ x.gain e t
def ceilP (e : Link p) (t : Time p) (s : Dir) (i : Point e t s) :=
   let a := d.pumpC e
   let b := d.point e t s i
   x.gain e t ≤ (d.pumpA e+d.pumpB e*Real.rpow b a)*bit (x.running e t) +
    d.pumpB e*a*Real.rpow b (a-1)*(df (x.flow e t) s-b*bit (x.running e t))
def piece (e : Link p) (t : Time p) (s : Dir) :=
   common d x e t s ∧ (∀ i,neighbor x e t s i) ∧
    (d.link e = .pipe → high d x e t s ∧ ∀ i,low d x e t s i) ∧
    (d.link e = .pump → floorP d x e t s ∧ ∀ i,ceilP d x e t s i)
theorem env (hd : (gold p).accepts d) (e : Link p) (t : Time p) (s : Dir)
    (u : enabled d e s) :
    piece d x e t s ↔ envelope d (mask x) e t s := by
  have pos (i : Point e t s) := (((hd.2.1 e t s).2.2 u).1 i).1
  have eq (i : Point e t s) (a : ℝ) := powEq _ a (pos i)
  have bz (i : Point e t s) :
      bit (if i.val>0 then x.segment e t s i else false) =
        if i.val>0 then bit (x.segment e t s i) else 0 := by split <;> simp [bit]
  dsimp only [piece,common,neighbor,high,low,floorP,ceilP,z,box,envelope,mask]
  simp only [adj,bz,dfEq,eq]
  rcases u with v|⟨v,_⟩
  · simp only [v, show (LinkKind.pipe = LinkKind.pump) = False by decide,show (LinkKind.pump = LinkKind.pipe) = False by decide,decide_eq_true_eq,if_false,if_true,Bool.false_eq_true,imp_self, false_implies,
      and_true, true_implies,zero_add,Fin.val_zero,gt_iff_lt,lt_self_iff_false,and_true,true_and,Finset.mul_sum,mul_assoc,mul_add,mul_left_comm,mul_comm]
    constructor
    · rintro ⟨⟨b,c,k,m⟩,n,t,g⟩
      exact ⟨m,c,k,t,fun i => ⟨b i,g i,n i⟩⟩
    · rintro ⟨m,c,k,t,u⟩
      exact ⟨⟨fun i => (u i).1,c,k,m⟩,fun i => (u i).2.2,t,fun i => (u i).2.1⟩
  · simp only [v, show (LinkKind.pipe = LinkKind.pump) = False by decide,show (LinkKind.pump = LinkKind.pipe) = False by decide,decide_eq_true_eq,if_true,if_false,false_implies,true_implies,true_and,
      Fin.val_zero,gt_iff_lt,lt_self_iff_false,and_true,true_and]
    constructor
    · rintro ⟨⟨b,c,k,m⟩,n,t,g⟩
      exact ⟨m,c,k,t,fun i => ⟨b i,g i,n i⟩⟩
    · rintro ⟨m,c,k,t,u⟩
      exact ⟨⟨fun i => (u i).1,c,k,m⟩,fun i => (u i).2.2,t,fun i => (u i).2.1⟩
theorem refineMask (e : Link p) (t : Time p) (s : Dir)
    (h : envelope d x e t s) : envelope d (mask x) e t s := by
  have eq : (mask x).segment e t s = x.segment e t s := by
    funext i;by_cases a : i.val>0
    · simp [mask,a]
    · have b : i=0 := Fin.ext (by simp;omega)
      rw [b];simp [mask,h.2.2.1]
  unfold envelope;rw [eq];exact h
def localRows (e : Link p) (t : Time p) :=
  let i := d.source e
  let j := d.dest e
  let h := x.head i t.castSucc-x.head j t.castSucc
  let hlo := d.loHead i t.castSucc-d.hiHead j t.castSucc
  let hhi := d.hiHead i t.castSucc-d.loHead j t.castSucc
  let w := bit (x.running e t)
  let q := x.flow e t
  let b := bit (x.direction e t)
  (∀ s,box (d.dirLow e t s*dirFlag (x.direction e t) s) (df q s)
        (if s then max (d.high e t) 0*b else max (-d.low e t) 0*(1-b))) ∧
  (d.link e = .valve → box (d.low e t*w) q (d.high e t*w) ∧ box (hlo*(1-w)) h (hhi*(1-w))) ∧
  (d.link e = .pump → box (d.dirLow e t true*w) q (d.high e t*w) ∧ 0 ≤ x.gain e t ∧ 0 ≤ q ∧
     box (hlo*(1-w)) (x.gain e t+h) (hhi*(1-w))) ∧
  ∀ s, d.link e = .pipe → bit (x.running e t) = 0 ∧ x.drop e t true - x.drop e t false=h ∧
    box 0 (x.drop e t s) (if s then b*max hhi 0 else (1-b)*max (-hlo) 0)
theorem localEq (e : Link p) (t : Time p) : localArc d x e t ↔ localRows d x e t := by
  have inv (q : ℝ) : dirFlow q false = 0 ↔ 0 ≤ q := by
    simp [dirFlow,max_eq_left_iff]
  have bz (b : Bool) : bit b = 0 ↔ b=false := by cases b <;> norm_num [bit]
  simp only [localArc,localRows,inv,bz]
  apply and_congr
  · apply forall_congr';intro s
    cases s <;> simp [dirFlow,dirFlag,df,max_comm]
  apply and_congr
  · simp only [mul_comm]
  apply and_congr
  · simp only [mul_comm,add_comm,and_assoc,and_left_comm,and_comm]
  · constructor
    · intro h s e
      obtain ⟨u,v,g⟩ := h e
      refine ⟨u,v,?_⟩
      cases s
      · simpa [dirFlag,max_comm] using g false
      · simpa [dirFlag,max_comm] using g true
    · intro h' h
      refine ⟨(h' false h).1,(h' false h).2.1,?_⟩
      intro s;cases s
      · simpa [dirFlag,max_comm] using (h' false h).2.2
      · simpa [dirFlag,max_comm] using (h' true h).2.2
def Nrow (i : Node p) (t : Time p) :=
  let q := nodeFlow d x.toPlan i t
  let outY := ∑ e, if d.source e = i then bit (x.direction e t) else 0
  let inN := ∑ e, ((if d.dest e = i then bit (x.direction e t) else 0)+
    (if d.source e = i then 1-bit (x.direction e t) else 0))
  let deg := ∑ e,((if d.source e = i then (1:ℝ) else 0)+(if d.dest e = i then 1 else 0))
  ((d.node i = .demand → q = d.demand i t) ∧ (d.node i = .reservoir → 0 ≤ q) ∧
   (d.node i = .tank → box (d.minTankFlow i t) q (d.maxTankFlow i t))) ∧
  (d.node i = .tank → WholeReference.volume d x.toPlan i t.succ =
    WholeReference.volume d x.toPlan i t.castSucc-d.duration t*q) ∧
  (d.node i = .reservoir ∨ d.node i = .demand ∧ d.demand i t > 0 → 1 ≤ outY) ∧
  (d.node i = .demand ∧ d.demand i t < 0 → 1 ≤ inN) ∧
  (d.node i = .demand ∧ d.demand i t = 0 ∧ deg = 2 → inN = 1)
def Vrow (i : Node p) :=
  (∀ t,box (d.loHead i t) (x.head i t) (d.hiHead i t)) ∧
  (∀ t,d.node i = .reservoir → x.head i t = d.prescribed i t) ∧
  (∀ t,d.node i = .tank → 0 ≤ WholeReference.volume d x.toPlan i t) ∧
  (d.node i = .tank → WholeReference.volume d x.toPlan i 0 = d.initialVolume i ∧
     d.initialVolume i ≤ WholeReference.volume d x.toPlan i (Fin.last _)) ∧
  ∀ t,Nrow d x i t
theorem nodes (hd : (gold p).accepts d) (i : Node p) : nodesOK d x i ↔ Vrow d x i := by
  have key (t : Time p) := connector (fun e => d.source e=i) (fun e => d.dest e=i) (fun e => bit (x.direction e t))
  dsimp only at key
  constructor
  · rintro ⟨a,b,q⟩
    refine ⟨fun t => (a t).1,fun t => (a t).2,?_,b,?_⟩
    · intro t h
      unfold WholeReference.volume;rw [pi4]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr ((hd.2.2 i t h).trans (a t).1.1))
    · intro t
      obtain ⟨u,v,w⟩ := q t
      have c := key t
      dsimp only [Nrow]
      rw [c.1,c.2.1]
      refine ⟨⟨fun h => (w h).1,fun h => (v h).1,fun h => (u h).1⟩,fun h => (u h).2,?_,?_,?_⟩
      · rintro (h|⟨h,e⟩)
        · exact (v h).2
        · exact (w h).2.1 (by rw [(w h).1];exact e)
      · rintro ⟨h,e⟩;exact (w h).2.2.1 (by rw [(w h).1];exact e)
      · rintro ⟨h,e,n⟩
        have z := (w h).1.trans e
        exact c.2.2.mpr ⟨(w h).2.2.2.1 z,(w h).2.2.2.2 z⟩ (by exact_mod_cast n)
  · rintro ⟨a,b,_,v,w⟩
    refine ⟨fun t => ⟨a t,b t⟩,v,?_⟩
    intro t
    have h := w t
    have c := key t
    dsimp only [Nrow] at h
    rw [c.1,c.2.1] at h
    obtain ⟨⟨m,n,j⟩,e,o,u,y⟩ := h
    refine ⟨fun g => ⟨j g,e g⟩,fun g => ⟨n g,o (Or.inl g)⟩,?_⟩
    intro g
    have z (a : nodeFlow d x.toPlan i t=0) := c.2.2.mp (fun h =>
      y ⟨g,(m g).symm.trans a,by exact_mod_cast h⟩)
    exact ⟨m g,fun q => o (Or.inr ⟨g,by rw [← m g];exact q⟩),
      fun q => u ⟨g,by rw [← m g];exact q⟩,fun a => (z a).1,fun a => (z a).2⟩
def combined : Prop :=
  (∀ i,Vrow d x i) ∧ (∀ e t,localRows d x e t) ∧
  (∀ e,d.link e=.pump → pumpTime d x e) ∧
  (∀ e t s, enabled d e s → piece d x e t s)
theorem encodeRows (y : Y p) :
  (submitted p).feasible d y ↔ combined d (decode y) := by
  let w := decode y
  have net (i : Node p) (t : Time p) : (∑ e,((if d.source e=i then w.flow e t else 0)-
      (if d.dest e=i then w.flow e t else 0))) = nodeFlow d w.toPlan i t := Finset.sum_sub_distrib
  dsimp only [submitted]
  have volE (i : Node p) (t : Date p) : Real.pi / 4 * (d.diameter i*d.diameter i)*(y.1.head i t-d.bottom i t) =
      WholeReference.volume d w.toPlan i t := vol d w i t
  dsimp only [w,decode] at net
  simp only [net,volE]
  constructor
  · rintro ⟨a,b,c,f,g,h,r,v,z,m,k,u,p1,p2,q1,q2,l,o,n,s,src,snk,cnt⟩
    refine ⟨fun i => ⟨a i,b i,f i,h i,fun t => ⟨c i t,g i t,src i t,snk i t,cnt i t⟩⟩,
      fun e t => ⟨r e t,v e t,z e t,m e t⟩,?_,?_⟩
    · intro e pr
      refine ⟨s e pr,fun t j => ⟨?_,fun b c => o e t j ⟨pr,b,c⟩,fun b c => n e t j ⟨pr,b,c⟩⟩⟩
      intro y
      obtain ⟨l1,l2⟩ := l e j t ⟨pr,y⟩
      exact ⟨l2,by rw [←neg_sub];exact neg_le.mp l1⟩
    · intro e t s en
      refine ⟨k e t s en,fun i => u e t s i en,fun l => ⟨p1 e t s l,fun i => p2 e t s i l⟩,?_⟩
      intro pump
      have ps : s=true := by rcases en with v|v;rw [v] at pump;contradiction;exact v.2
      exact ⟨q1 e t s ⟨pump,ps⟩,fun i => q2 e t s i ⟨pump,ps⟩⟩
  · rintro ⟨n,g,q,e⟩
    have u := fun i => (n i).2.2.2.2
    refine ⟨fun i => (n i).1,fun i => (n i).2.1,fun i t => (u i t).1,fun i => (n i).2.2.1,
      fun i t => (u i t).2.1,fun i => (n i).2.2.2.1,fun i t => (g i t).1,
      fun i t => (g i t).2.1,fun i t => (g i t).2.2.1,fun i t => (g i t).2.2.2,
      fun i t s a => (e i t s a).1,fun i t s x a => (e i t s a).2.1 x,
      fun i t s a => ((e i t s (Or.inl a)).2.2.1 a).1,fun i t s j a => ((e i t s (Or.inl a)).2.2.1 a).2 j,
      fun i t s a => ((e i t s (Or.inr a)).2.2.2 a.1).1,fun i t s j a => ((e i t s (Or.inr a)).2.2.2 a.1).2 j,
      ?_,fun i j t a => ((q i a.1).2 j t).2.1 a.2.1 a.2.2,fun i j t a => ((q i a.1).2 j t).2.2 a.2.1 a.2.2,
      fun i a => (q i a).1,fun i t => (u i t).2.2.1,fun i t => (u i t).2.2.2.1,fun i t => (u i t).2.2.2.2⟩
    intro i t j a
    have b := ((q i a.1).2 j t).1 a.2
    exact ⟨by simpa only [neg_sub] using neg_le_neg b.2,b.1⟩
theorem fullClaim : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := by
  intro p;apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    refine ⟨encode x,(encodeRows d _).mpr ?_,rfl,by dsimp only [gold,WholeReference.model,submitted,encode,mask,decode,bit];rw [Finset.sum_comm]⟩
    rw [re]
    exact ⟨fun i => (nodes d x hd i).mp (h.1 i),fun e t => (localEq d x e t).mp (h.2.1 e t),
      h.2.2.1,fun e t s a => (env d x hd e t s a).mpr (refineMask d x e t s (h.2.2.2 e t s a))⟩
  · intro d hd y h
    obtain ⟨n,g,q,u⟩ := (encodeRows d y).mp h
    exact ⟨mask (decode y),⟨fun i => (nodes d (decode y) hd i).mpr (n i),
      fun e t => (localEq d (decode y) e t).mpr (g e t),q,fun e t s a => (env d _ hd e t s a).mp (u e t s a)⟩,
      rfl,by dsimp only [gold,WholeReference.model,submitted,encode,mask,decode,bit];rw [Finset.sum_comm]⟩
end Water
end
#print axioms Water.pi4
#print axioms Water.powEq
#print axioms Water.connector
#print axioms Water.nodes
#print axioms Water.env
#print axioms Water.fullClaim

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := Water.fullClaim
#print axioms R13exact
#check R13exact
#check Water.pi4
#check Water.powEq
#check Water.connector
#check Water.nodes
#check Water.env
#check Water.fullClaim
