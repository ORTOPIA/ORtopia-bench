import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals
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
-- import Mathlib.MeasureTheory.Integral.IntervalIntegral
-- import Mathlib.Analysis.SpecialFunctions.Integrals
namespace Road
open WholeReference Finset MeasureTheory
variable {p : Parameter} {d : Input p}
def jump (b c : ℝ) := (Set.Ici b).indicator (fun _ => c)
theorem smooth (a t b c : ℝ) : IntervalIntegrable (jump b c) volume a t := by
  have h : IntervalIntegrable (fun _ => c) volume a t := intervalIntegrable_const
  exact ⟨h.1.indicator measurableSet_Ici,h.2.indicator measurableSet_Ici⟩
theorem primitive (a t b c : ℝ) (hat : a ≤ t) :
    (∫ u in a..t, jump b c u) = c*(max (t-b) 0-max (a-b) 0) := by
  unfold jump
  rw [intervalIntegral.integral_of_le hat,setIntegral_indicator measurableSet_Ici]
  rcases le_or_lt b a with h|h
  · have cut : Set.Ioc a t ∩ Set.Ici b = Set.Ioc a t :=
      Set.inter_eq_left.mpr (fun _ hu => h.trans hu.1.le)
    rw [cut,← intervalIntegral.integral_of_le hat,intervalIntegral.integral_const,
      max_eq_left (sub_nonneg.mpr (h.trans hat)),max_eq_left (sub_nonneg.mpr h),smul_eq_mul]
    ring
  · have cut : Set.Ioc a t ∩ Set.Ici b = Set.Icc b t := by
      ext x
      exact ⟨fun hx => ⟨hx.2,hx.1.2⟩,fun hx => ⟨⟨h.trans_le hx.1,hx.2⟩,hx.1⟩⟩
    rw [cut,max_eq_right (sub_nonpos.mpr h.le)]
    rcases le_or_lt b t with l|l
    · rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le l,
        intervalIntegral.integral_const,smul_eq_mul,max_eq_left (sub_nonneg.mpr l)]
      ring
    · rw [Set.Icc_eq_empty_of_lt l,max_eq_right (sub_nonpos.mpr l.le)];simp
def shift (d : Input p) (i : Fin 6) :=
  jump (d.changeTime i) (d.speed i.succ-d.speed i.castSucc)
def speed (d : Input p) (u : ℝ) := d.speed 0 + ∑ i,shift d i u
theorem intShift (d : Input p) (a t : ℝ) :
    IntervalIntegrable (fun u => ∑ i,shift d i u) volume a t := by
  simpa only [sum_apply] using IntervalIntegrable.sum (f:=shift d) univ (a:=a) (b:=t)
    (fun i _ => smooth a t _ _)
theorem integrated (d : Input p) {a t : ℝ} (hat : a ≤ t) :
    (∫ u in a..t,speed d u) = distanceAt d t-distanceAt d a := by
  unfold speed distanceAt
  rw [intervalIntegral.integral_add intervalIntegrable_const (intShift d a t),
    intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_finset_sum (f:=shift d) (fun i _ => smooth _ _ _ _)]
  simp only [shift,primitive a t _ _ hat,mul_sub,sum_sub_distrib]
  ring
theorem six (f : Fin 6 → ℝ) :
    ∑ i,f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]; rfl
theorem period (hd : (gold p).accepts d) (u : ℝ) :
    ∃ i : Fin 7, speed d u=d.speed i := by
  have order := hd.2.2.2.2.2.2.2
  unfold speed
  rw [six]
  have step0 : shift d 0 u = if d.changeTime 0 ≤ u then d.speed 1-d.speed 0 else 0 := by rfl
  have step1 : shift d 1 u = if d.changeTime 1 ≤ u then d.speed 2-d.speed 1 else 0 := by rfl
  have step2 : shift d 2 u = if d.changeTime 2 ≤ u then d.speed 3-d.speed 2 else 0 := by rfl
  have step3 : shift d 3 u = if d.changeTime 3 ≤ u then d.speed 4-d.speed 3 else 0 := by rfl
  have step4 : shift d 4 u = if d.changeTime 4 ≤ u then d.speed 5-d.speed 4 else 0 := by rfl
  have step5 : shift d 5 u = if d.changeTime 5 ≤ u then d.speed 6-d.speed 5 else 0 := by rfl
  rw [step0,step1,step2,step3,step4,step5]
  by_cases h0 : d.changeTime 0 ≤ u
  swap
  · refine ⟨0,?_⟩
    have h1 : ¬d.changeTime 1 ≤ u := fun e => h0 ((order 0 1 (by decide)).le.trans e)
    have h2 : ¬d.changeTime 2 ≤ u := fun e => h0 ((order 0 2 (by decide)).le.trans e)
    have h3 : ¬d.changeTime 3 ≤ u := fun e => h0 ((order 0 3 (by decide)).le.trans e)
    have h4 : ¬d.changeTime 4 ≤ u := fun e => h0 ((order 0 4 (by decide)).le.trans e)
    have h5 : ¬d.changeTime 5 ≤ u := fun e => h0 ((order 0 5 (by decide)).le.trans e)
    rw [if_neg h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5]
    <;> ring
  by_cases h1 : d.changeTime 1 ≤ u
  swap
  · refine ⟨1,?_⟩
    have h2 : ¬d.changeTime 2 ≤ u := fun e => h1 ((order 1 2 (by decide)).le.trans e)
    have h3 : ¬d.changeTime 3 ≤ u := fun e => h1 ((order 1 3 (by decide)).le.trans e)
    have h4 : ¬d.changeTime 4 ≤ u := fun e => h1 ((order 1 4 (by decide)).le.trans e)
    have h5 : ¬d.changeTime 5 ≤ u := fun e => h1 ((order 1 5 (by decide)).le.trans e)
    rw [if_pos h0,if_neg h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5]
    <;> ring
  by_cases h2 : d.changeTime 2 ≤ u
  swap
  · refine ⟨2,?_⟩
    have h3 : ¬d.changeTime 3 ≤ u := fun e => h2 ((order 2 3 (by decide)).le.trans e)
    have h4 : ¬d.changeTime 4 ≤ u := fun e => h2 ((order 2 4 (by decide)).le.trans e)
    have h5 : ¬d.changeTime 5 ≤ u := fun e => h2 ((order 2 5 (by decide)).le.trans e)
    rw [if_pos h0,if_pos h1,if_neg h2,if_neg h3,if_neg h4,if_neg h5]
    <;> ring
  by_cases h3 : d.changeTime 3 ≤ u
  swap
  · refine ⟨3,?_⟩
    have h4 : ¬d.changeTime 4 ≤ u := fun e => h3 ((order 3 4 (by decide)).le.trans e)
    have h5 : ¬d.changeTime 5 ≤ u := fun e => h3 ((order 3 5 (by decide)).le.trans e)
    rw [if_pos h0,if_pos h1,if_pos h2,if_neg h3,if_neg h4,if_neg h5]
    <;> ring
  by_cases h4 : d.changeTime 4 ≤ u
  swap
  · refine ⟨4,?_⟩
    have h5 : ¬d.changeTime 5 ≤ u := fun e => h4 ((order 4 5 (by decide)).le.trans e)
    rw [if_pos h0,if_pos h1,if_pos h2,if_pos h3,if_neg h4,if_neg h5]
    <;> ring
  by_cases h5 : d.changeTime 5 ≤ u
  swap
  · refine ⟨5,?_⟩
    rw [if_pos h0,if_pos h1,if_pos h2,if_pos h3,if_pos h4,if_neg h5]
    <;> ring
  · refine ⟨6,?_⟩
    rw [if_pos h0,if_pos h1,if_pos h2,if_pos h3,if_pos h4,if_pos h5]
    <;> ring
theorem lower (hd : (gold p).accepts d) :
    ∃ c : ℝ,0<c ∧ ∀ a t : ℝ,a ≤ t → c*(t-a) ≤ distanceAt d t-distanceAt d a := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ d.speed univ_nonempty
  refine ⟨d.speed i,hd.2.2.2.2.2.1 i,?_⟩
  intro a t h
  have g (u : ℝ) : d.speed i ≤ speed d u := by
    obtain ⟨j,e⟩ := period hd u
    rw [e];exact hi _ (mem_univ _)
  have e := intervalIntegral.integral_mono h (intervalIntegrable_const (c:=d.speed i))
    (intervalIntegrable_const.add (intShift d a t)) g
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at e
  rw [← integrated d h]
  exact e
theorem increasing (hd : (gold p).accepts d) : StrictMono (distanceAt d) := by
  obtain ⟨c,hc,h⟩ := lower hd
  exact fun a b e => sub_pos.mp ((mul_pos hc (sub_pos.mpr e)).trans_le (h a b e.le))
def hits (d : Input p) (i j : Site p) (a y : ℝ) :=
  0 ≤ y ∧ (∫ u in a..a+y,speed d u)=d.distance i j
theorem travel (hd : (gold p).accepts d) (i j : Site p) (a : ℝ) : ∃! y,hits d i j a y := by
  obtain ⟨c,hc,h⟩ := lower hd
  have l : a ≤ a+d.distance i j/c := le_add_of_nonneg_right (div_nonneg (hd.1 i j) hc.le)
  have up : distanceAt d a+d.distance i j ≤ distanceAt d (a+d.distance i j/c) := by
    have v := h _ _ l
    rw [add_sub_cancel_left,mul_div_cancel₀ _ hc.ne'] at v
    linarith
  have cont : Continuous (distanceAt d) := by
    unfold distanceAt
    exact (continuous_const.mul continuous_id).add
      (continuous_finset_sum _ (fun k _ => continuous_const.mul
        ((continuous_id.sub continuous_const).max continuous_const)))
  obtain ⟨b,hb,e⟩ := intermediate_value_Icc l cont.continuousOn (show distanceAt d a+d.distance i j ∈ _ from
    ⟨le_add_of_nonneg_right (hd.1 _ _),up⟩)
  refine ⟨b-a,⟨sub_nonneg.mpr hb.1,?_⟩,?_⟩
  · rw [add_sub_cancel,integrated d hb.1,e,add_sub_cancel_left]
  · rintro t ⟨z,m⟩
    rw [integrated d (le_add_of_nonneg_right z)] at m
    have b' : a+t=b := (increasing hd).injective (by linarith)
    linarith
theorem fifo (hd : (gold p).accepts d) {i j : Site p} {a b s t : ℝ}
    (e : hits d i j a s) (f : hits d i j b t) (h : a ≤ b) : a+s ≤ b+t := by
  have g := e.2
  have k := f.2
  rw [integrated d (le_add_of_nonneg_right e.1)] at g
  rw [integrated d (le_add_of_nonneg_right f.1)] at k
  exact (increasing hd).le_iff_le.mp (by linarith [(increasing hd).monotone h])
def arc (d : Input p) (i j : Site p) (a t : ℝ) :=
  i≠j ∧ d.early j ≤ t ∧ t ≤ d.late j ∧ ∃ y, hits d i j a y ∧ a+y ≤ t
theorem exactArc (hd : (gold p).accepts d) (i j : Site p) (a t : ℝ) :
    link d i j a t ↔ arc d i j a t := by
  constructor
  · rintro ⟨k,l,m,n,r⟩
    obtain ⟨y,v,_⟩ := travel hd i j a
    have f := v.2
    rw [integrated d (le_add_of_nonneg_right v.1)] at f
    exact ⟨k,n,r,y,v,(increasing hd).le_iff_le.mp (by linarith)⟩
  · rintro ⟨k,n,r,y,⟨l,f⟩,e⟩
    rw [integrated d (le_add_of_nonneg_right l)] at f
    exact ⟨k,(le_add_of_nonneg_right l).trans e,by linarith [(increasing hd).monotone e],n,r⟩
abbrev Stops (p : Parameter) := List (Site p × ℝ)
-- The projection to request j contains exactly its two ordered events,
-- or is empty. true denotes pickup and false denotes delivery.
def trace (j : Req p) : Stops p → List Bool
  | [] => []
  | (.pickup i,_)::l => if i=j then true :: trace j l else trace j l
  | (.drop i,_)::l => if i=j then false :: trace j l else trace j l
  | _::l => trace j l
def due (S B : Finset (Req p)) (l : Stops p) (j : Req p) :=
  if j∈B then trace j l = [false] else
    if j∈S then trace j l=[] else trace j l=[] ∨ trace j l=[true,false]
def compatible (S B : Finset (Req p)) (l : Stops p) := ∀ j,due S B l j
theorem nilDue (S B : Finset (Req p)) : compatible S B [] ↔ B=∅ := by
  constructor
  · intro h
    apply eq_empty_of_forall_not_mem
    intro j k
    have q := h j
    simp [due,k,trace] at q
  · intro h
    intro j
    simp [due,h,trace]
theorem pickup (S B : Finset (Req p)) (sub : B⊆S) (l : Stops p) (i : Req p) (s : ℝ) :
    compatible S B ((.pickup i,s)::l) ↔ i∉S ∧ compatible (insert i S) (insert i B) l := by
  have same (j : Req p) (e : i≠j) :
      due S B ((.pickup i,s)::l) j ↔ due (insert i S) (insert i B) l j := by
    simp [due,trace,e,Ne.symm e]
  have hit : due S B ((.pickup i,s)::l) i ↔ i∉S ∧ due (insert i S) (insert i B) l i := by
    by_cases a : i∈B
    · simp [due,a,trace,sub a]
    · by_cases b : i∈S <;> simp [due,a,b,trace]
  constructor
  · intro h
    refine ⟨(hit.mp (h i)).1,fun j => ?_⟩
    by_cases e : i=j
    · subst j;exact (hit.mp (h i)).2
    · exact (same j e).mp (h j)
  · rintro ⟨a,h⟩ j
    by_cases e : i=j
    · subst j;exact hit.mpr ⟨a,h i⟩
    · exact (same j e).mpr (h j)
theorem dropoff (S B : Finset (Req p)) (sub : B⊆S) (l : Stops p) (i : Req p) (s : ℝ) :
    compatible S B ((.drop i,s)::l) ↔ i∈B ∧ compatible S (B.erase i) l := by
  have same (j : Req p) (e : i≠j) :
      due S B ((.drop i,s)::l) j ↔ due S (B.erase i) l j := by
    simp [due,trace,e,Ne.symm e]
  have hit : due S B ((.drop i,s)::l) i ↔ i∈B ∧ due S (B.erase i) l i := by
    by_cases a : i∈B
    · simp [due,a,trace,sub a]
    · by_cases b : i∈S <;> simp [due,a,b,trace]
  constructor
  · intro h
    refine ⟨(hit.mp (h i)).1,fun j => ?_⟩
    by_cases e : i=j
    · subst j;exact (hit.mp (h i)).2
    · exact (same j e).mp (h j)
  · rintro ⟨a,h⟩ j
    by_cases e : i=j
    · subst j;exact hit.mpr ⟨a,h i⟩
    · exact (same j e).mpr (h j)
def timing (d : Input p) (finish : ℝ) (prev : Site p) (dep load : ℝ) : Stops p → Prop
  | [] => load=0 ∧ arc d prev .sink dep finish
  | (v,s)::l => arc d prev v dep s ∧
      match v with
      | .source | .sink => False
      | .pickup i => 0 ≤ load+d.quantity i ∧ load+d.quantity i ≤ d.capacity ∧
          timing d finish v (s+d.service v) (load+d.quantity i) l
      | .drop i => 0 ≤ load-d.quantity i ∧ load-d.quantity i ≤ d.capacity ∧
          timing d finish v (s+d.service v) (load-d.quantity i) l
theorem traceRoute (hd : (gold p).accepts d) (f : ℝ) (prev : Site p) (a q : ℝ)
    (lo : 0≤q) (hi : q≤d.capacity) (S B : Finset (Req p)) (sub : B⊆S) (l : Stops p) :
    walk d f prev a q S B l ↔ timing d f prev a q l ∧ compatible S B l := by
  induction l generalizing prev a q S B with
  | nil => rw [walk,timing,exactArc hd,nilDue];tauto
  | cons e l ih =>
    obtain ⟨v,s⟩ := e
    rw [walk,timing,exactArc hd]
    cases v with
    | source => simp
    | sink => simp
    | pickup i =>
      rw [pickup _ _ sub]
      have nn := add_nonneg lo (hd.2.2.1 i)
      have rec' := ih (.pickup i) (s+d.service (.pickup i)) _ nn
      have subs : insert i B ⊆ insert i S := insert_subset_insert i sub
      constructor
      · rintro ⟨e,t,r,w⟩
        have b := (rec' r _ _ subs).mp w
        exact ⟨⟨e,nn,r,b.1⟩,t,b.2⟩
      · rintro ⟨⟨e,_,r,w⟩,t,z⟩
        exact ⟨e,t,r,(rec' r _ _ subs).mpr ⟨w,z⟩⟩
    | drop i =>
      rw [dropoff _ _ sub]
      have up : q-d.quantity i ≤ d.capacity := by linarith [hd.2.2.1 i]
      have subs : B.erase i ⊆ S := (erase_subset i B).trans sub
      constructor
      · rintro ⟨e,t,r,w⟩
        have b := (ih (.drop i) (s+d.service (.drop i)) _ r up _ _ subs).mp w
        exact ⟨⟨e,r,up,b.1⟩,t,b.2⟩
      · rintro ⟨⟨e,r,_,w⟩,t,z⟩
        exact ⟨e,t,r,(ih _ _ _ r up _ _ subs).mpr ⟨w,z⟩⟩
def allowed (d : Input p) (r : Route p) (A : Finset (Req p)) :=
  d.early .source ≤ -d.service .source ∧ -d.service .source ≤ d.late .source ∧
  timing d r.returnTime .source 0 0 r.stops ∧
  ∀ j, trace j r.stops=if j∈A then [true,false] else []
def assigned (r : Route p) := univ.filter fun j => served r j
theorem seen (j : Req p) (l : Stops p) :
    l.any (fun e => decide (e.1 = .pickup j)) = true ↔ true ∈ trace j l := by
  induction l with
  | nil => simp [trace]
  | cons e l ih =>
    obtain ⟨v,s⟩ := e
    cases v with
    | source | sink => simp only [List.any_cons,trace];simpa using ih
    | pickup i | drop i =>
      by_cases e : i=j <;> simp only [List.any_cons,Bool.or_eq_true,decide_eq_true_eq,ih,trace] <;> simp [e]
theorem chosen (r : Route p) (j : Req p) : j∈assigned r ↔ true∈trace j r.stops := by
  simp only [assigned,mem_filter,mem_univ,true_and,served,seen]
theorem toRoute (hd : (gold p).accepts d) (r : Route p) (h : legalRoute d r) :
    allowed d r (assigned r) := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨u,v⟩ := (traceRoute hd _ _ _ _ le_rfl hd.2.2.2.1 _ _ (empty_subset _) _).mp c
  refine ⟨a,b,u,fun j => ?_⟩
  have e := v j
  simp [due] at e
  rw [if_congr (chosen r j) rfl rfl]
  rcases e with t|t <;> simp [t]
theorem fromRoute (hd : (gold p).accepts d) {r : Route p} {A : Finset (Req p)}
    (h : allowed d r A) : legalRoute d r ∧ A=assigned r := by
  obtain ⟨a,b,c,q⟩ := h
  refine ⟨⟨a,b,(traceRoute hd _ _ _ _ le_rfl hd.2.2.2.1 _ _ (empty_subset _) _).mpr
    ⟨c,fun j => ?_⟩⟩,?_⟩
  · by_cases e : j∈A <;>simp [due,q,e]
  · ext j
    rw [chosen,q]
    by_cases e : j∈A <;>simp [e]
theorem countPositions {f a q : ℝ} {v : Site p} {l : Stops p} (h : timing d f v a q l) :
    l.length = ∑ j,(trace j l).length := by
  induction l generalizing a q v with
  | nil => simp [trace]
  | cons e l ih =>
    obtain ⟨u,s⟩ := e
    rw [timing] at h
    cases u with
    | source | sink => exact h.2.elim
    | pickup i =>
      have length := ih h.2.2.2
      have m : (1:ℕ)=∑ j,if j=i then 1 else 0 := by simp
      rw [List.length_cons,length,Nat.succ_eq_add_one,m]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by
        by_cases e : i=j
        · subst i;simp [trace]
        · simp [trace,e,Ne.symm e]
    | drop i =>
      have length := ih h.2.2.2
      have m : (1:ℕ)=∑ j,if j=i then 1 else 0 := by simp
      rw [List.length_cons,length,Nat.succ_eq_add_one,m]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => by
        by_cases e : i=j
        · subst i;simp [trace]
        · simp [trace,e,Ne.symm e]
theorem lengthRule {r : Route p} {A : Finset (Req p)} (h : allowed d r A) :
    r.stops.length=2*A.card := by
  rw [countPositions h.2.2.1]
  calc
    _ = ∑ j,if j ∈ A then 2 else (0:ℕ) := by
      apply sum_congr rfl;intro j _;rw [h.2.2.2];split <;> rfl
    _ = _ := by rw [← sum_filter];simp [mul_comm]
theorem projected (j : Req p) (l : Stops p) :
    (Site.pickup j ∈ l.map Prod.fst ↔ true ∈ trace j l) ∧
    (Site.drop j ∈ l.map Prod.fst ↔ false ∈ trace j l) := by
  induction l with
  | nil => simp [trace]
  | cons e l ih =>
    obtain ⟨u,s⟩ := e
    cases u with
    | source | sink => simp only [trace,List.map_cons,List.mem_cons,ih.1,ih.2]; simp
    | pickup i | drop i =>
      by_cases e : i=j
      · subst i;simp only [trace,List.map_cons,List.mem_cons,ih.1,ih.2];simp
      · simp only [trace,List.map_cons,List.mem_cons,ih.1,ih.2];simp [e,Ne.symm e]
theorem noDuplicates {f a q : ℝ} {v : Site p} {l : Stops p}
    (h : timing d f v a q l) (q' : ∀ j, (trace j l).Nodup) :
    (l.map Prod.fst).Nodup := by
  induction l generalizing a q v with
  | nil => exact List.nodup_nil
  | cons e l ih =>
    obtain ⟨u,s⟩ := e
    rw [timing] at h
    rw [List.map_cons,List.nodup_cons]
    cases u with
    | source | sink => exact h.2.elim
    | pickup i =>
      have z := q' i
      simp only [trace,if_true,List.nodup_cons] at z
      refine ⟨fun e => z.1 ((projected i l).1.mp e),ih h.2.2.2 (fun j => ?_)⟩
      by_cases e : i=j
      · subst j;exact z.2
      · simpa only [trace,if_neg e] using q' j
    | drop i =>
      have z := q' i
      simp only [trace,if_true,List.nodup_cons] at z
      refine ⟨fun e => z.1 ((projected i l).2.mp e),ih h.2.2.2 (fun j => ?_)⟩
      by_cases e : i=j
      · subst j;exact z.2
      · simpa only [trace,if_neg e] using q' j
theorem distinct {r : Route p} {A : Finset (Req p)} (h : allowed d r A) :
    (r.stops.map Prod.fst).Nodup := by
  apply noDuplicates h.2.2.1
  intro j
  rw [h.2.2.2]
  split <;> decide
-- The active vehicles are indexed from 0 up to m-1. An equivalence to
-- their old names is recorded to recover the original identities.
abbrev Used (x : Plan p) := {k // (x k).isSome=true}
def chosenRoute (x : Plan p) (k : Used x) := (x k.val).get k.property
theorem getRoute (x : Plan p) (k : Used x) : x k.val = some (chosenRoute x k) := by
  unfold chosenRoute
  exact (Option.some_get _).symm
structure Fleet (p : Parameter) where
  plan : Plan p
  m : ℕ
  index : Fin m ≃ Used plan
  jobs : Fin m → Finset (Req p)
def vehicle (x : Fleet p) (i : Fin x.m) := chosenRoute x.plan (x.index i)
def name (x : Fleet p) (i : Fin x.m) := (x.index i).val
theorem inj (x : Fleet p) : Function.Injective (name x) :=
  Subtype.val_injective.comp x.index.injective
theorem bound (x : Fleet p) : x.m ≤ p.vehicles := by
  simpa using Fintype.card_le_of_injective _ (inj x)
theorem findRoute (x : Fleet p) {k} {r} (h : x.plan k=some r) :
    ∃ i, name x i=k ∧ vehicle x i=r := by
  let u : Used x.plan := ⟨k,by rw [h];rfl⟩
  obtain ⟨i,e⟩ := x.index.surjective u
  have l : name x i=k := congrArg Subtype.val e
  refine ⟨i,l,?_⟩
  have v : x.plan (name x i) = some (vehicle x i) := getRoute _ _
  rw [l,h] at v
  exact (Option.some.inj v).symm
theorem overFleet {α : Type} [AddCommMonoid α] (x : Fleet p) (f : Route p → α) :
    (∑ i,f (vehicle x i)) = ∑ k, match x.plan k with | none => 0 | some r => f r := by
  apply Fintype.sum_of_injective _ (inj x)
  · intro k h
    cases e : x.plan k with
    | none => rfl
    | some r =>
      obtain ⟨i,a,_⟩ := findRoute x e
      exact (h ⟨i,a⟩).elim
  · intro i
    have v : x.plan (name x i)=some (vehicle x i) := getRoute _ _
    rw [v]
def customers (x : Fleet p) (j : Req p) := ∑ i,if j∈x.jobs i then 1 else (0:ℕ)
def runs (d : Input p) (x : Fleet p) := ∀ i, allowed d (vehicle x i) (x.jobs i)
def valid (d : Input p) (x : Fleet p) :=
  x.m ≤ p.vehicles ∧ runs d x ∧ ∀ j,customers x j ≤ 1
theorem exactCount (hd : (gold p).accepts d) {x : Fleet p} (h : runs d x) (j : Req p) :
    customers x j = countAt x.plan j := by
  have w := overFleet x (fun r => if served r j then 1 else (0:ℕ))
  refine Eq.trans ?_ w
  apply sum_congr rfl
  intro i _
  rw [(fromRoute hd (h i)).2]
  simp [assigned]
def encode (x : Plan p) : Fleet p :=
  let e := (Fintype.equivFin (Used x)).symm
  ⟨x,_,e,fun i => assigned (chosenRoute x (e i))⟩
theorem introduce (hd : (gold p).accepts d) {x : Plan p} (h : (gold p).feasible d x) :
    valid d (encode x) := by
  have w : runs d (encode x) :=
    fun i => toRoute hd _ (h.1 _ _ (getRoute x ((encode x).index i)))
  exact ⟨bound _,w,fun j => (exactCount hd w j).le.trans (h.2 j)⟩
theorem restore (hd : (gold p).accepts d) {x : Fleet p} (h : valid d x) :
    (gold p).feasible d x.plan := by
  constructor
  · intro k r e
    obtain ⟨i,_,rfl⟩ := findRoute x e
    exact (fromRoute hd (h.2.1 i)).1
  · intro j
    rw [← exactCount hd h.2.1]
    exact h.2.2 j
def income (d : Input p) (x : Fleet p) :=
  ∑ i, ((∑ j ∈ x.jobs i,d.profit j) - d.timeRate*(vehicle x i).returnTime - d.fixedCost)
theorem benefit (hd : (gold p).accepts d) {x : Fleet p} (h : runs d x) :
    income d x = (gold p).value d x.plan := by
  have revenue : (∑ i,∑ j ∈ x.jobs i,d.profit j) = ∑ j,d.profit j*(countAt x.plan j:ℝ) := by
    simp only [← exactCount hd h,customers,Nat.cast_sum,mul_sum]
    rw [sum_comm (s:=univ (α:=Req p))]
    apply sum_congr rfl
    intro i _
    calc
      _ = ∑ j,if j∈x.jobs i then d.profit j else 0 := by
        rw [← sum_filter];simp
      _ = _ := by
        apply sum_congr rfl
        intro j _
        split <;>simp
  unfold income
  simp only [sub_sub,sum_sub_distrib]
  rw [revenue,overFleet x (fun r => d.timeRate*r.returnTime+d.fixedCost)]
  rfl
def original (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _ => Fleet p
  accepts := fun _ => True
  feasible := valid
  observe := fun _ x => x.plan
  value := income
  sense := .max
end Road
open Road
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (original p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d hd x h
    have w := introduce hd h
    exact ⟨encode x,w,rfl,benefit hd w.2.1⟩
  · intro d hd x h
    exact ⟨x.plan,restore hd h,rfl,(benefit hd h.2.1).symm⟩
end
#print axioms Road.period
#print axioms Road.integrated
#print axioms Road.travel
#print axioms Road.fifo
#print axioms Road.exactArc
#print axioms Road.traceRoute
#print axioms Road.toRoute
#print axioms Road.fromRoute
#print axioms Road.exactCount
#print axioms Road.distinct
#print axioms Road.lengthRule
#print axioms Road.introduce
#print axioms Road.restore
#print axioms Road.benefit
#print axioms effective

#check Road.period
#check Road.integrated
#check Road.travel
#check Road.fifo
#check Road.exactArc
#check Road.traceRoute
#check Road.toRoute
#check Road.fromRoute
#check Road.exactCount
#check Road.distinct
#check Road.lengthRule
#check Road.introduce
#check Road.restore
#check Road.benefit
#check effective
