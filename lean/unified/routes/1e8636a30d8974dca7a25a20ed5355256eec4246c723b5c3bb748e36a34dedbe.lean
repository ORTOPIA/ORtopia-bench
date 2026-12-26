import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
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
-- import Mathlib.Topology.Algebra.InfiniteSum.Constructions
open Lean in
macro "refadmissible" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetArrivalScopes") "admissible"
open Lean in
macro "refnext" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetArrivalScopes") "next"
open Lean in
macro "refreward" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetArrivalScopes") "reward"
open Lean in
macro "refeveryHistory" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetArrivalScopes") "everyHistory"
open Lean in
macro "refexpected" : term => do
  return mkIdent <| Name.str (Name.str (Name.num `_private.SelectedModel 0) "FleetArrivalScopes") "expected"

open FleetArrivalScopes
open scoped BigOperators
def generalLaw (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) :=
  let m := FleetArrivalScopes.model .rolling p
  { m with accepts := fun d => m.accepts d ∧ 0<p.locations ∧ 0<p.types ∧ 0<p.customers }
theorem originalInputs (p : GParam) (d : GInput p) (h : (gold p).accepts d) :
    (generalLaw p).accepts d := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
#print axioms originalInputs
set_option maxHeartbeats 12000000
namespace Fleet
set_option maxHeartbeats 130000
set_option maxRecDepth 1100
variable {p : GParam}

abbrev Date (p : GParam) := Fin p.periods
abbrev Sample (p : GParam) (n : ℕ) := Fin n → Demand p
abbrev Film (p : GParam) (n : ℕ) := Sample p n → ℕ → State p
abbrev Pre (p : GParam) := ℕ → State p → ℝ
abbrev Post (p : GParam) := Date p → State p → Demand p → ℝ
abbrev Data (p : GParam) := Plan p × Film p p.periods × Pre p × Post p × (Date p → ℝ)

def weight (s : State p) (k : K p) := ∑ i, ∑ j, (s i k j : ℝ)
def stock (d : Input p) (s : State p) := ∀ k, weight s k = weight d.initial k
def active (d : Input p) (t n : ℕ) (w : Sample p n) := ∀ i, d.mass (t+i.val) (w i) > 0
abbrev possible (d : Input p) (w : Sample p p.periods) := ∀ i, d.mass i.val (w i) > 0
def trips (x : Action p) (i j : I p) (k : K p) :=
  (x.empty i j k:ℝ) + ∑ c, (x.loaded i j k c:ℝ)
def initial (s : State p) (i : I p) (k : K p) :=
  ∑ h : Fin p.window, if h.val=0 then (s i k h:ℝ) else 0
def carry (s : State p) (i : I p) (k : K p) (r : Fin p.window) :=
  ∑ h : Fin p.window, if h.val=r.val+1 then (s i k h:ℝ) else 0
def assign (s : State p) (m : Demand p) (x : Action p) :=
  (∀ i k, ∑ j, trips x i j k = initial s i k) ∧
  ∀ i j c, (∑ k, (x.loaded i j k c:ℝ)) ≤ (m i j c:ℝ)
def graph (d : Input p) (s : State p) (m : Demand p) (x : Action p) (y : State p) :=
  assign s m x ∧
    ∀ j k r, (y j k r:ℝ) = carry s j k r +
      ∑ i, if d.travel i j=r.val+1 then trips x i j k else 0
def gain (d : Input p) (t : ℕ) (x : Action p) :=
  ∑ i, ∑ j, ∑ k, ((∑ c, d.profit t i j k c * (x.loaded i j k c : ℝ)) -
      d.emptyCost t i j k * (x.empty i j k : ℝ))
def charge (d : Input p) (t : Date p) (b : ℝ) :=
  (∀ i j k, |d.emptyCost t.val i j k| ≤ b ∧ ∀ c, |d.profit t.val i j k c| ≤ b) ∧
  ∃ i j k, b=|d.emptyCost t.val i j k| ∨ ∃ c, b=|d.profit t.val i j k c|
def runTotal (d : Input p) (u : Plan p) (r : Film p p.periods) (w : Sample p p.periods) :=
  ∑ t : Date p, gain d t.val (u.choose t.val (r w t.val) (w t))
def rows (d : Input p) (u : Plan p) (r : Film p p.periods) (v : Pre p) (z : Post p)
    (b : Date p → ℝ) :=
  (∀ w n, n ≤ p.periods → stock d (r w n)) ∧
  (∀ w, r w 0 = d.initial) ∧
  (∀ w (t : Date p), possible d w → graph d (r w t.val) (w t) (u.choose t.val (r w t.val) (w t)) (r w (t.val+1))) ∧
  (∀ w (t : Date p) i j k c, possible d w →
      let x := u.choose t.val (r w t.val) (w t)
      (x.empty i j k:ℝ) ≤ weight d.initial k ∧ (x.loaded i j k c:ℝ) ≤ weight d.initial k) ∧
  ((∀ t, charge d t (b t)) ∧
    (∀ w, possible d w → |runTotal d u r w| ≤ (∑ k, weight d.initial k) * (∑ t,b t))) ∧
  (∀ s, stock d s → v p.periods s=0) ∧
  (∀ (t : Date p) s m, stock d s ∧ d.mass t.val m > 0 →
    (∀ x y, graph d s m x y → z t s m ≥ gain d t.val x + v (t.val+1) y) ∧
    ∃ x y, graph d s m x y ∧ z t s m = gain d t.val x + v (t.val+1) y) ∧
  (∀ (t : Date p) s, stock d s → v t.val s = ∑' m, d.mass t.val m * z t s m)

lemma verbatim (d : Input p) (u : Plan p) (r : Film p p.periods) (v : Pre p) (z : Post p) (b : Date p → ℝ) :
    (submitted p).feasible d (u,r,v,z,b) ↔ rows d u r v z b := Iff.rfl

def travel (d : Input p) (s : State p) (x : Action p) : State p :=
  refnext .rolling d s 0 x
lemma pick (n k : ℕ) (f : Fin n → ℕ) :
    (∑ h : Fin n, if h.val=k then (f h:ℝ) else 0) =
      ((if ht : k < n then f ⟨k,ht⟩ else 0 : ℕ) : ℝ) := by
  by_cases ht : k < n
  · rw [dif_pos ht,Finset.sum_eq_single (a:=⟨k,ht⟩)]
    · simp
    · intro j _ hj
      exact if_neg (fun he => hj (Fin.ext he))
    · simp
  · rw [dif_neg ht,Nat.cast_zero]
    exact Finset.sum_eq_zero fun h _ => if_neg (by omega)
lemma assign_iff (s : State p) (m : Demand p) (x : Action p) :
    assign s m x ↔ refadmissible s m x := by
  change _ ↔ ((∀ i k, (∑ j, (x.empty i j k + ∑ c, x.loaded i j k c)) =
    if h : 0 < p.window then s i k ⟨0,h⟩ else 0) ∧
    ∀ i j c, (∑ k,x.loaded i j k c) ≤ m i j c)
  simp only [assign,trips,initial,pick,←Nat.cast_sum,←Nat.cast_add,Nat.cast_inj,Nat.cast_le]
lemma reach (d : Input p) (s : State p) (x : Action p) (j : I p) (k : K p) (r : Fin p.window) :
    (travel d s x j k r:ℝ) = carry s j k r +
      ∑ i, if d.travel i j=r.val+1 then trips x i j k else 0 := by
  change (( (if h : r.val+1 < p.window then s j k ⟨r.val+1,h⟩ else 0) +
      ∑ i, if d.travel i j=r.val+1 then x.empty i j k + ∑ c, x.loaded i j k c else 0 : ℕ) : ℝ) = _
  simp only [carry,pick,trips,Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]

lemma graph_iff (d : Input p) (s : State p) (m : Demand p) (x : Action p) (y : State p) :
    graph d s m x y ↔ refadmissible s m x ∧ y = travel d s x := by
  rw [graph,assign_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext j k r
    exact Nat.cast_injective (R:=ℝ) ((h j k r).trans (reach d s x j k r).symm)
  · rintro rfl
    exact reach d s x


variable {n t : ℕ}
def cons (a : Demand p) (w : Sample p n) : Sample p (n+1) := Fin.cons a w
def split (p : GParam) (n : ℕ) : Demand p × Sample p n ≃ Sample p (n+1) where
  toFun := fun z => cons z.1 z.2
  invFun := fun w => (w 0,Fin.tail w)
  left_inv := by intro z; simp [cons]
  right_inv := by intro w; exact Fin.cons_self_tail w

lemma shift (t : ℕ) (i : Fin n) : t+i.succ.val=t+1+i.val := by
  simp [Nat.add_assoc,Nat.add_comm 1]
lemma active_cons (d : Input p) (t : ℕ) (a : Demand p) (w : Sample p n) :
    active d t (n+1) (cons a w) ↔ 0 < d.mass t a ∧ active d (t+1) n w := by
  constructor
  · intro h
    exact ⟨by simpa [cons] using h 0,fun i => by simpa only [cons,shift,Fin.cons_succ] using h i.succ⟩
  · rintro ⟨h,hw⟩ i
    cases i using Fin.cases with
    | zero => simpa [cons] using h
    | succ j => simpa only [cons,Fin.cons_succ,shift] using hw j
lemma possible_eq (d : Input p) (w : Sample p p.periods) :
    active d 0 p.periods w ↔ possible d w := by simp [active,possible]
def prob (d : Input p) (t : ℕ) (w : Sample p n) := ∏ i, d.mass (t+i.val) (w i)
lemma prob_cons (d : Input p) (t : ℕ) (a : Demand p) (w : Sample p n) :
    prob d t (cons a w) = d.mass t a * prob d (t+1) w := by
  rw [prob,Fin.prod_univ_succ]
  simp only [cons,Fin.cons_zero,Fin.cons_succ,shift,Fin.val_zero,Nat.add_zero,prob]
lemma vanish {d : Input p} (hd : (generalLaw p).accepts d) (h : t+n ≤ p.periods)
    {w : Sample p n} (hw : ¬active d t n w) : prob d t w = 0 := by
  unfold active at hw
  push_neg at hw
  obtain ⟨i,hi⟩ := hw
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (le_antisymm hi ((hd.1.2.2.2.2.2 (t+i.val) (by omega)).1 (w i)))
lemma prob_nonneg {d : Input p} (hd : (generalLaw p).accepts d) (h : t+n ≤ p.periods)
    (w : Sample p n) : 0 ≤ prob d t w := by
  apply Finset.prod_nonneg
  intro i _
  exact (hd.1.2.2.2.2.2 (t+i.val) (by omega)).1 _
lemma summableProb {d : Input p} (hd : (generalLaw p).accepts d) (h : t+n ≤ p.periods) :
    Summable (fun w : Sample p n => prob d t w) := by
  induction n generalizing t with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    have small := ih (t:=t+1) (by omega)
    have one := hd.1.2.2.2.2.2 t (by omega)
    apply (split p n).summable_iff.mp
    apply (summable_prod_of_nonneg (fun z => prob_nonneg hd h (split p n z))).mpr
    constructor
    · intro a
      exact (small.mul_left (d.mass t a)).congr (fun w => (prob_cons _ _ a w).symm)
    · refine (one.2.1.mul_right (∑' w : Sample p n, prob d (t+1) w)).congr ?_
      intro a
      rw [← tsum_mul_left]
      exact tsum_congr (fun w => (prob_cons _ _ a w).symm)
lemma sumCons {d : Input p} (hd : (generalLaw p).accepts d) (h : t+(n+1) ≤ p.periods)
    (f : Sample p (n+1) → ℝ) (hgf : Summable (fun w => prob d t w * f w)) :
    (∑' w, prob d t w * f w) =
    ∑' a, d.mass t a * ∑' w : Sample p n, prob d (t+1) w * f (cons a w) := by
  let g := fun w => prob d t w * f w
  have hg : Summable g := hgf
  have hgs : Summable (fun z => g (split p n z)) := hg.comp_injective (split p n).injective
  rw [←(split p n).tsum_eq g,tsum_prod hgs]
  apply tsum_congr
  intro a
  rw [←tsum_mul_left]
  apply tsum_congr
  intro w
  change prob d t (cons a w) * _ = _
  rw [prob_cons,mul_assoc]
  rfl
lemma normal {d : Input p} (hd : (generalLaw p).accepts d) (h : t+n ≤ p.periods) :
    (∑' w : Sample p n, prob d t w) = 1 := by
  induction n generalizing t with
  | zero => simp [tsum_fintype,prob]
  | succ n ih =>
    have x := sumCons hd h (fun _ => 1) (by simpa only [mul_one] using summableProb hd h)
    simp only [mul_one] at x
    rw [x,ih (t:=t+1) (by omega)]
    simp only [mul_one]
    exact (hd.1.2.2.2.2.2 t (by omega)).2.2
lemma path {d : Input p} (hd : (generalLaw p).accepts d) (h : t+n ≤ p.periods) :
    ∃ w, active d t n w := by
  by_contra hn
  push_neg at hn
  have eq := normal hd h
  simp only [fun w => vanish hd h (hn w),tsum_zero,zero_ne_one] at eq
lemma gain_eq (d : Input p) (t : ℕ) (x : Action p) : gain d t x = refreward d t x := by
  change _ = ∑ i, ∑ j, ∑ k, (-d.emptyCost t i j k * (x.empty i j k : ℝ) +
    ∑ c, d.profit t i j k c * (x.loaded i j k c : ℝ))
  simp only [gain,sub_eq_add_neg,neg_mul,add_comm]


def follows (d : Input p) (u : Plan p) (n t : ℕ) (s : State p) (r : Film p n) :=
  ∀ w, active d t n w → r w 0 = s ∧ ∀ i : Fin n,
    graph d (r w i.val) (w i) (u.choose (t+i.val) (r w i.val) (w i)) (r w (i.val+1))
def shifted (r : Film p (n+1)) (a : Demand p) : Film p n :=
  fun w j => r (cons a w) (j+1)
def reward (d : Input p) (u : Plan p) (t : ℕ) (r : Film p n) (w : Sample p n) :=
  ∑ i : Fin n, gain d (t+i.val) (u.choose (t+i.val) (r w i.val) (w i))
def ad (d : Input p) (u : Plan p) (n t : ℕ) (s : State p) :=
    refeveryHistory .rolling d u n t s
def ev (d : Input p) (u : Plan p) (n t : ℕ) (s : State p) :=
    refexpected .rolling d u n t s
lemma base_ev (d : Input p) (u : Plan p) (n t : ℕ) (s : State p) :
    ev d u (n+1) t s = ∑' a : Demand p, d.mass t a *
      (gain d t (u.choose t s a)+ev d u n (t+1) (travel d s (u.choose t s a))) := by
  simp only [gain_eq]
  rfl
lemma base_ad (d : Input p) (u : Plan p) (n t : ℕ) (s : State p) :
    ad d u (n+1) t s ↔ ∀ a, 0 < d.mass t a →
      refadmissible s a (u.choose t s a) ∧ ad d u n (t+1) (travel d s (u.choose t s a)) := Iff.rfl

variable {d : Input p} {u : Plan p} {s : State p}

lemma after_cons {r : Film p (n+1)} (hf : follows d u (n+1) t s r)
    {a : Demand p} (ha : 0 < d.mass t a) {w : Sample p n} (hw : active d (t+1) n w) :
    refadmissible s a (u.choose t s a) ∧ shifted r a w 0 = travel d s (u.choose t s a) := by
  obtain ⟨h0,hh⟩ := hf _ ((active_cons _ _ _ _).mpr ⟨ha,hw⟩)
  have hg := (graph_iff _ _ _ _ _).mp (hh 0)
  unfold cons at h0
  simpa only [shifted,Fin.val_zero, Nat.add_zero, h0, cons, Fin.cons_zero] using hg

lemma continuation {r : Film p (n+1)} (hf : follows d u (n+1) t s r)
    {a : Demand p} (ha : 0 < d.mass t a) :
    follows d u n (t+1) (travel d s (u.choose t s a)) (shifted r a) := by
  intro w hw
  refine ⟨(after_cons hf ha hw).2,?_⟩
  intro i
  have hz := (hf _ ((active_cons _ _ _ _).mpr ⟨ha,hw⟩)).2 i.succ
  simpa only [shifted,cons,Fin.cons_succ,shift,Fin.val_succ, Nat.add_assoc,Nat.add_comm 1] using hz

lemma recover (hd : (generalLaw p).accepts d) {r : Film p n} (hf : follows d u n t s r)
    (h : t+n ≤ p.periods) : ad d u n t s := by
  induction n generalizing t s with
  | zero => exact True.intro
  | succ n ih =>
    rw [base_ad]
    intro a ha
    obtain ⟨w,hw⟩ := path hd (show t+1+n ≤ p.periods by omega)
    exact ⟨(after_cons hf ha hw).1,ih (continuation hf ha) (by omega)⟩

lemma objective (hd : (generalLaw p).accepts d) {r : Film p n} (hf : follows d u n t s r)
    (h : t+n ≤ p.periods) (hgf : Summable (fun w => prob d t w * reward d u t r w)) :
    (∑' w, prob d t w * reward d u t r w) = ev d u n t s := by
  induction n generalizing t s with
  | zero =>
    change _ = 0
    simp [reward]
  | succ n ih =>
    rw [sumCons hd h _ hgf, base_ev]
    apply tsum_congr
    intro a
    by_cases ha : 0 < d.mass t a
    · have hb : t+1+n ≤ p.periods := by omega
      have eq (w : Sample p n) : prob d (t+1) w * reward d u t r (cons a w) =
          prob d (t+1) w * gain d t (u.choose t s a) +
          prob d (t+1) w * reward d u (t+1) (shifted r a) w := by
        by_cases hw : active d (t+1) n w
        · have h0 := (hf _ ((active_cons _ _ _ _).mpr ⟨ha,hw⟩)).1
          rw [←mul_add,reward,Fin.sum_univ_succ,Fin.val_zero,h0]
          simp only [reward,shifted,cons,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Nat.add_zero,shift]
          rfl
        · simp only [vanish hd hb hw,zero_mul,add_zero]
      have sectionSum : Summable (fun w : Sample p n => prob d (t+1) w * reward d u t r (cons a w)) := by
        have inj : Function.Injective (fun w : Sample p n => cons a w) := by
          intro w v hh
          have h1 := congrArg Fin.tail hh
          simpa [cons] using h1
        refine ((hgf.comp_injective inj).div_const (d.mass t a)).congr ?_
        intro w
        dsimp only [Function.comp_apply]
        rw [prob_cons,mul_assoc,mul_div_cancel_left₀ _ ha.ne']
      have rest : Summable (fun w : Sample p n => prob d (t+1) w * reward d u (t+1) (shifted r a) w) := by
        refine (sectionSum.sub ((summableProb hd hb).mul_right (gain d t (u.choose t s a)))).congr ?_
        intro w
        simp only [Pi.sub_apply,eq,add_sub_cancel_left]
      simp only [eq]
      rw [tsum_add ((summableProb hd hb).mul_right _) rest,
          tsum_mul_right,normal hd hb,one_mul,ih (continuation hf ha) hb rest]
    · have hz := le_antisymm (le_of_not_gt ha) ((hd.1.2.2.2.2.2 t (by omega)).1 a)
      rw [hz,zero_mul,zero_mul]

theorem generate (hf : ad d u n t s) :
    ∃ r : Film p n, follows d u n t s r := by
  induction n generalizing t s with
  | zero => exact ⟨fun _ _ => s,fun _ _ => ⟨rfl,fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    have ex (a : Demand p) : ∃ r : Film p n, 0 < d.mass t a →
        follows d u n (t+1) (travel d s (u.choose t s a)) r := by
      by_cases ha : 0 < d.mass t a
      · obtain ⟨r,h⟩ := ih (((base_ad _ _ _ _ _).mp hf a ha).2)
        exact ⟨r,fun _ => h⟩
      · exact ⟨fun _ _ => s,fun h => False.elim (ha h)⟩
    choose R hR using ex
    let r : Film p (n+1) := fun w j =>
      if j=0 then s else R (w 0) (Fin.tail w) (j-1)
    refine ⟨r,?_⟩
    intro w hw
    obtain ⟨⟨a,z⟩,rfl⟩ := (split p n).surjective w
    change active d t (n+1) (cons a z) at hw
    change r (cons a z) 0 = s ∧ _
    obtain ⟨ha,hz⟩ := (active_cons _ _ _ _).mp hw
    have h := hR a ha z hz
    constructor
    · exact if_pos rfl
    · intro i
      change graph d (r (cons a z) i.val) (cons a z i)
        (u.choose (t+i.val) (r (cons a z) i.val) (cons a z i)) (r (cons a z) (i.val+1))
      cases i using Fin.cases with
      | zero =>
        rw [graph_iff]
        simpa [r,cons] using And.intro (((base_ad _ _ _ _ _).mp hf a ha).1) h.1
      | succ j =>
        simpa only [r,shift,Fin.val_succ,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
                    cons,Fin.cons_zero,Fin.tail_cons,Fin.cons_succ,Nat.add_assoc,Nat.add_comm 1] using h.2 j


lemma noLoad (hw : 0 < p.window) (s : State p) (m : Demand p) :
    ∃ x, assign s m x := by
  let x : Action p := ⟨fun i j k => if i=j then s i k ⟨0,hw⟩ else 0,fun _ _ _ _ => 0⟩
  refine ⟨x,(assign_iff _ _ _).mpr ?_⟩
  exact ⟨fun i k => by simp [x,hw],fun i j c => by simp [x]⟩

lemma actBound {m : Demand p} {x : Action p} (ha : assign s m x) (hw : 0 < p.window)
    (i j : I p) (k : K p) (c : C p) :
    x.empty i j k ≤ s i k ⟨0,hw⟩ ∧ x.loaded i j k c ≤ s i k ⟨0,hw⟩ := by
  have he := ((assign_iff s m x).mp ha).1 i k
  rw [dif_pos hw] at he
  have hx : x.empty i j k + ∑ z, x.loaded i j k z ≤ s i k ⟨0,hw⟩ := by
    rw [←he]
    exact Finset.single_le_sum (f:=fun b => x.empty i b k + ∑ z, x.loaded i b k z)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact ⟨(Nat.le_add_right _ _).trans hx,
    (Finset.single_le_sum (f:=x.loaded i j k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans
      ((Nat.le_add_left _ _).trans hx)⟩

abbrev legalAction (s : State p) (m : Demand p) := {x : Action p // assign s m x}
lemma finiteActions (hw : 0 < p.window) (hc : 0 < p.customers) (s : State p) (m : Demand p) :
    Finite (legalAction s m) := by
  let pack : legalAction s m →
      ((i : I p) → I p → (k : K p) → Fin (s i k ⟨0,hw⟩+1)) ×
      ((i : I p) → I p → (k : K p) → C p → Fin (s i k ⟨0,hw⟩+1)) :=
    fun x => (fun i j k => ⟨_,Nat.lt_succ_of_le (actBound x.property hw i j k ⟨0,hc⟩).1⟩,
              fun i j k c => ⟨_,Nat.lt_succ_of_le (actBound x.property hw i j k c).2⟩)
  apply Finite.of_injective pack
  rintro ⟨⟨e,l⟩,hx⟩ ⟨⟨e',l'⟩,hy⟩ he
  have h1 : e=e' := funext fun i => funext fun j => funext fun k =>
    congrArg (fun f => (f.1 i j k).val) he
  have h2 : l=l' := funext fun i => funext fun j => funext fun k => funext fun c =>
    congrArg (fun f => (f.2 i j k c).val) he
  subst e' l'
  rfl

def best (d : Input p) (t : ℕ) (s : State p) (m : Demand p) (v : State p → ℝ) :=
  sSup {z | ∃ x : legalAction s m, z = gain d t x.val + v (travel d s x.val)}
lemma optimum (hd : (generalLaw p).accepts d) (t : ℕ) (s : State p) (m : Demand p) (v : State p → ℝ) :
    (∀ x y, graph d s m x y → best d t s m v ≥ gain d t x + v y) ∧
    ∃ x y, graph d s m x y ∧ best d t s m v = gain d t x + v y := by
  haveI := finiteActions hd.1.2.1 hd.2.2.2 s m
  obtain ⟨x0,h0⟩ := noLoad hd.1.2.1 s m
  haveI : Nonempty (legalAction s m) := ⟨⟨x0,h0⟩⟩
  obtain ⟨x,hx⟩ := Finite.exists_max
    (fun a : legalAction s m => gain d t a.val + v (travel d s a.val))
  have eq : best d t s m v = gain d t x.val + v (travel d s x.val) := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨x,rfl⟩,fun _ ⟨y,hy⟩ => hy.le.trans (hx y)⟩
  rw [eq]
  constructor
  · intro a b h
    obtain ⟨ha,rfl⟩ := (graph_iff _ _ _ _ _).mp h
    exact hx ⟨a,(assign_iff _ _ _).mpr ha⟩
  · exact ⟨x.val,travel d s x.val,(graph_iff _ _ _ _ _).mpr
      ⟨(assign_iff _ _ _).mp x.property,rfl⟩,rfl⟩

def back (d : Input p) : ℕ → Pre p
| 0 => fun _ _ => 0
| n+1 => fun t s => ∑' m, d.mass t m * best d t s m (back d n (t+1))
def V (d : Input p) : Pre p := fun t => back d (p.periods-t) t
def W (d : Input p) : Post p := fun t s m => best d t.val s m (V d (t.val+1))
lemma Vfinal (d : Input p) (s : State p) : V d p.periods s = 0 := by
  simp [V,back]
lemma Vnext (d : Input p) (t : Date p) (s : State p) :
    V d t.val s = ∑' m, d.mass t.val m * W d t s m := by
  have h : p.periods-t.val = p.periods-(t.val+1)+1 := by omega
  simp only [V,W,h,back]

lemma cap_exists (hd : (generalLaw p).accepts d) (t : Date p) : ∃ b, charge d t b := by
  haveI : Nonempty (I p × I p × K p × Option (C p)) :=
    ⟨⟨⟨0,hd.2.1⟩,⟨0,hd.2.1⟩,⟨0,hd.2.2.1⟩,none⟩⟩
  let f : I p × I p × K p × Option (C p) → ℝ := fun ⟨i,j,k,c⟩ =>
    Option.elim c |d.emptyCost t.val i j k| (fun z => |d.profit t.val i j k z|)
  obtain ⟨⟨i,j,k,c⟩,h⟩ := Finite.exists_max f
  refine ⟨f (i,j,k,c),fun a b l => ⟨h (a,b,l,none),fun z => h (a,b,l,some z)⟩,i,j,k,?_⟩
  cases c with
  | none => exact Or.inl rfl
  | some z => exact Or.inr ⟨z,rfl⟩


lemma at_lag {a : ℕ} (ha : 0 < a) (hb : a ≤ p.window) (r : ℝ) :
    (∑ i : Fin p.window, if a=i.val+1 then r else 0) = r := by
  rw [Finset.sum_eq_single (a:=⟨a-1,by omega⟩)]
  · exact if_pos (by dsimp;omega)
  · intro j _ hj
    exact if_neg (fun he => hj (Fin.ext (by dsimp;omega)))
  · simp

lemma relocation (s : State p) (k : K p) (i : I p) :
    (∑ r, carry s i k r) + initial s i k = ∑ h, (s i k h : ℝ) := by
  unfold carry initial
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val=0
  · simp [hj]
  · rw [at_lag (p:=p) (Nat.pos_of_ne_zero hj) j.isLt.le,if_neg hj,add_zero]

lemma conservation (hd : (generalLaw p).accepts d) {m : Demand p} {x : Action p} {y : State p}
    (hr : graph d s m x y) (k : K p) : weight y k = weight s k := by
  let f := fun (j : I p) (r : Fin p.window) (i : I p) =>
    if d.travel i j = r.val+1 then trips x i j k else 0
  have h (j : I p) : ∑ r, ∑ i, f j r i = ∑ i, trips x i j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => at_lag (p:=p) (hd.1.2.2.1 i j).1 (hd.1.2.2.1 i j).2 _
  have e (j : I p) : (∑ r, (y j k r:ℝ)) =
      (∑ r, carry s j k r) + ∑ i, trips x i j k := by
    rw [←h,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => hr.2 j k r
  unfold weight
  simp only [e]
  rw [Finset.sum_add_distrib,Finset.sum_comm (f:=fun j i => trips x i j k),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [hr.1.1 j k,relocation]

lemma inventory {r : Film p n} (hd : (generalLaw p).accepts d) (hf : follows d u n t s r)
    {w : Sample p n} (hw : active d t n w) (h : stock d s) (j : ℕ) (hj : j ≤ n) :
    stock d (r w j) := by
  induction j with
  | zero => rw [(hf w hw).1];exact h
  | succ j ih =>
    intro k
    exact (conservation hd ((hf w hw).2 ⟨j,hj⟩) k).trans (ih (by omega) k)
lemma initialBound (s : State p) (k : K p) (i : I p) :
    initial s i k ≤ ∑ j, (s i k j : ℝ) := by
  apply Finset.sum_le_sum
  intro j _
  split
  · exact le_rfl
  · exact Nat.cast_nonneg _
lemma nonnegative (s : State p) (k : K p) : 0 ≤ weight s k :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
lemma oneAction (hd : (generalLaw p).accepts d) {m : Demand p} {x : Action p}
    (ha : assign s m x) (i j : I p) (k : K p) (c : C p) :
    (x.empty i j k:ℝ) ≤ weight s k ∧ (x.loaded i j k c:ℝ) ≤ weight s k := by
  have e : (s i k ⟨0,hd.1.2.1⟩ : ℝ) ≤ weight s k :=
    (Finset.single_le_sum (f:=fun j => (s i k j:ℝ)) (fun _ _ => Nat.cast_nonneg _)
       (Finset.mem_univ _)).trans
    (Finset.single_le_sum (f:=fun i => ∑ j, (s i k j:ℝ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ _))
  have hb := actBound ha hd.1.2.1 i j k c
  exact ⟨(Nat.cast_le.mpr hb.1).trans e,(Nat.cast_le.mpr hb.2).trans e⟩


lemma totalTrips {m : Demand p} {x : Action p} (ha : assign s m x) :
    (∑ i, ∑ j, ∑ k, trips x i j k) ≤ ∑ k, weight s k := by
  have a (i : I p) : (∑ j, ∑ k, trips x i j k) = ∑ k, initial s i k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => ha.1 i k)
  simp only [a]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => initialBound _ k i
lemma costBound {x : Action p} {t : Date p} {b : ℝ} (h : charge d t b) (i j : I p) (k : K p) :
    |(∑ c, d.profit t.val i j k c * (x.loaded i j k c : ℝ)) -
     d.emptyCost t.val i j k * (x.empty i j k : ℝ)| ≤ trips x i j k * b := by
  have m (n : ℕ) (z : ℝ) (hz : |z| ≤ b) : |z*n| ≤ (n:ℝ)*b := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ (n:ℝ) from Nat.cast_nonneg n),mul_comm]
    exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)
  rw [trips,add_mul,Finset.sum_mul,add_comm]
  apply (abs_sub _ _).trans
  exact add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun c _ => m _ _ ((h.1 i j k).2 c)))) (m _ _ (h.1 i j k).1)
lemma gain_bound {m : Demand p} {x : Action p} (ha : assign s m x)
    {t : Date p} {b : ℝ} (h : charge d t b) :
    |gain d t.val x| ≤ (∑ k, weight s k)*b := by
  have nn : 0 ≤ b := by
    obtain ⟨i,j,k,_⟩ := h.2
    exact (abs_nonneg _).trans (h.1 i j k).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (totalTrips ha) nn)
  simp only [Finset.sum_mul]
  unfold gain
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun k _ => costBound (x:=x) h i j k)


lemma trace {r : Film p p.periods} {v : Pre p} {z : Post p} {b : Date p → ℝ}
    (hr : rows d u r v z b) : follows d u p.periods 0 d.initial r := by
  intro w hw
  exact ⟨hr.2.1 w,fun i => by simpa only [Nat.zero_add] using hr.2.2.1 w i ((possible_eq _ _).mp hw)⟩

lemma extend (hd : (generalLaw p).accepts d) (hf : (generalLaw p).feasible d u) :
    ∃ (r : Film p p.periods) (b : Date p → ℝ), rows d u r (V d) (W d) b := by
  obtain ⟨q,hq⟩ := generate (show ad d u p.periods 0 d.initial from hf)
  let r : Film p p.periods := fun w => if possible d w then q w else fun _ => d.initial
  choose b hb using cap_exists hd
  have h0 (w : Sample p p.periods) (hw : possible d w) : r w = q w := if_pos hw
  have inv (w : Sample p p.periods) (j : ℕ) (hj : j ≤ p.periods) : stock d (r w j) := by
    by_cases hw : possible d w
    · rw [h0 w hw]
      exact inventory hd hq ((possible_eq _ _).mpr hw) (fun _ => rfl) j hj
    · dsimp only [r]
      rw [if_neg hw]
      exact fun _ => rfl
  have hg (w : Sample p p.periods) (i : Date p) (hw : possible d w) :
      graph d (r w i.val) (w i) (u.choose i.val (r w i.val) (w i)) (r w (i.val+1)) := by
    rw [h0 w hw]
    simpa only [Nat.zero_add] using (hq w ((possible_eq _ _).mpr hw)).2 i
  refine ⟨r,b,inv,?_,hg,?_,⟨hb,?_⟩,fun s _ => Vfinal _ s,
    fun t s m _ => optimum hd t.val s m (V d (t.val+1)),fun t s _ => Vnext d t s⟩
  · intro w
    by_cases hw : possible d w
    · rw [h0 w hw]
      exact (hq w ((possible_eq _ _).mpr hw)).1
    · exact congrFun (if_neg hw : r w = fun _ => d.initial) 0
  · intro w i a j k c hw
    have hh := oneAction hd (hg w i hw).1 a j k c
    rw [inv w i.val i.isLt.le k] at hh
    exact hh
  · intro w hw
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i _
    have he := gain_bound (hg w i hw).1 (hb i)
    have hval : (∑ k, weight (r w i.val) k) = ∑ k, weight d.initial k := Finset.sum_congr rfl fun k _ => inv w i.val i.isLt.le k
    rw [hval] at he
    exact he

lemma utility (hd : (generalLaw p).accepts d) {r : Film p p.periods} {v : Pre p} {z : Post p}
    {b : Date p → ℝ} (hr : rows d u r v z b) :
    (submitted p).value d (u,r,v,z,b) = (generalLaw p).value d u := by
  have hf := trace hr
  let bound := (∑ k, weight d.initial k) * (∑ i,b i)
  have hg : Summable (fun w => prob d 0 w * reward d u 0 r w) := by
    apply Summable.of_norm_bounded _ ((summableProb hd (show 0+p.periods ≤ p.periods by omega)).mul_right bound)
    intro w
    rw [Real.norm_eq_abs,abs_mul]
    by_cases hw : active d 0 p.periods w
    · have hp := prob_nonneg hd (show 0+p.periods ≤ p.periods by omega) w
      rw [abs_of_nonneg hp]
      apply mul_le_mul_of_nonneg_left _ hp
      simpa only [reward,Nat.zero_add,runTotal,bound] using hr.2.2.2.2.1.2 w ((possible_eq _ _).mp hw)
    · simp [vanish hd (by omega) hw]
  refine Eq.trans ?_ (objective hd hf (by omega) hg)
  change (∑' w, if possible d w then (∏ i, d.mass i.val (w i)) * runTotal d u r w else 0) = _
  apply tsum_congr
  intro w
  by_cases hw : possible d w
  · simp only [if_pos hw,prob,reward,runTotal,Nat.zero_add]
  · rw [if_neg hw,vanish hd (by omega) (mt (possible_eq d w).mp hw),zero_mul]
end Fleet
open Fleet

theorem effective (p : GParam) : PlanGraph.Equivalent (generalLaw p) (submitted p) := by
  apply PlanGraph.equivalentOfTransfers (a:=generalLaw p) (b:=submitted p) rfl
  · intro d hd u hu
    obtain ⟨r,b,hr⟩ := extend hd hu
    exact ⟨(u,r,V d,W d,b),(verbatim _ _ _ _ _ _).mpr hr,rfl,utility hd hr⟩
  · rintro d hd ⟨u,r,v,z,b⟩ hx
    have hr := (verbatim d u r v z b).mp hx
    exact ⟨u,recover hd (trace hr) (by omega),rfl,(utility hd hr).symm⟩
end
#print axioms Fleet.optimum
#print axioms Fleet.conservation
#print axioms Fleet.objective
#print axioms effective

#check effective

#check effective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  exact ⟨(effective p).1, fun d hd => (effective p).2 d (originalInputs p d hd)⟩
#print axioms R13exact
#check R13exact
#check originalInputs
#check Fleet.optimum
#check Fleet.conservation
#check Fleet.objective
#check effective
