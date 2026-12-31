import Mathlib.Tactic.Linarith
import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
namespace ControlPaths
open WholeReference PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
variable {p : Parameter} {d : Input p}
abbrev Axis (p : Parameter) := Fin p.nAxis
/-- Standard laws of a complete filtered space with a fixed continuous
representative of the driving process. No assumption about optimal values. -/
structure Law (d : Input p) : Prop where
  all : ∀ s {A : p.Omega → Prop}, (∀ w, A w) → d.almostSure s A
  inter : ∀ {s} {A B : p.Omega → Prop}, d.almostSure s A → d.almostSure s B →
    d.almostSure s (fun w => A w ∧ B w)
  mono : ∀ {s} {A B : p.Omega → Prop}, d.almostSure s A → (∀ w, A w → B w) → d.almostSure s B
  ae_expect : ∀ s (f g : p.Omega → p.Cost), d.almostSure s (fun w => f w = g w) →
    d.expect s f = d.expect s g
  complete : ∀ s f g, d.adapted s f → d.almostSure s (fun w => f w = g w) → d.adapted s g
  drive : ∀ s i w, d.cadlag (d.brownian s i w)
  c_zero : d.cadlag (fun _ => 0)
  c_comb : ∀ (a : Axis p → ℝ) (f : Axis p → ℝ → ℝ) (g : ℝ → ℝ),
    (∀ i, d.cadlag (f i)) → d.cadlag g → d.cadlag (fun t => g t + ∑ i, a i * f i t)
  a_comb : ∀ s (a : Axis p → ℝ) (f : Axis p → p.Omega → ℝ → ℝ) (g : p.Omega → ℝ → ℝ),
    (∀ i, d.adapted s (f i)) → d.adapted s g → d.adapted s (fun w t => g w t + ∑ i, a i * f i w t)
theorem finite (v : Law d) (s : p.Space) (f : Axis p → p.Omega → Prop)
    (h : ∀ i, d.almostSure s (f i)) : d.almostSure s (fun w => ∀ i, f i w) := by
  have aux (A : Finset (Axis p)) : d.almostSure s (fun w => ∀ i ∈ A, f i w) := by
    induction A using Finset.induction_on with
    | empty => exact v.all s (by simp)
    | @insert a B _ ih =>
      apply v.mono (v.inter (h a) ih)
      intro w hw i hi
      rcases Finset.mem_insert.mp hi with e|b
      · exact e.symm ▸ hw.1
      · exact hw.2 i b
  simpa using aux Finset.univ
def good (d : Input p) (x : Plan p) (w : p.Omega) : Prop := ∀ i, d.cadlag (x.control i w)
def version (d : Input p) (x : Plan p) : Plan p :=
  {x with control := fun i w => if good d x w then x.control i w else fun _ => 0}
def Same (d : Input p) (x y : Plan p) :=
  x.space = y.space ∧ d.almostSure x.space (fun w => ∀ i, x.control i w = y.control i w)
theorem retain (law : Law d) (x : Plan p) (h : (submitted p).feasible d x) :
    Same d x (version d x) := by
  refine ⟨rfl,law.mono (finite law x.space (fun i w => d.cadlag (x.control i w)) h.2.1) ?_⟩
  intro w hw i
  exact (if_pos (show good d x w from hw)).symm
theorem recover (law : Law d) (x : Plan p) (h : (model p).feasible d x) :
    (submitted p).feasible d x := by
  rcases h with ⟨ad,ca,ae⟩
  refine ⟨fun i => (ad i).1,fun i => law.all _ (fun w => (ca i w).1),?_,?_,?_⟩
  · exact fun i => law.mono ae (fun _ h => (h i).1)
  · exact fun i => law.mono ae (fun _ h a b ha hb =>
      ((h i).2 b (ha.trans hb)).2 a ⟨ha,hb⟩)
  · exact fun i => law.mono ae (fun _ h t ht => ((h i).2 t ht).1)
theorem project (ok : (model p).accepts d) (law : Law d) (x : Plan p)
    (h : (submitted p).feasible d x) : (model p).feasible d (version d x) := by
  have same := (retain law x h).2
  have ad (i : Axis p) : d.adapted x.space ((version d x).control i) :=
    law.complete _ _ _ (h.1 i) (law.mono same (fun _ e => e i))
  have ca (i : Axis p) (w : p.Omega) : d.cadlag ((version d x).control i w) := by
    dsimp only [version]
    split
    · exact (show good d x w from ‹_›) i
    · exact law.c_zero
  refine ⟨?_,?_,?_⟩
  · exact fun i => ⟨ad i,law.a_comb _ (d.matrix i) _ _ ad (ok.2.2.2 x.space i).1⟩
  · exact fun i w => ⟨ca i w,law.c_comb (d.matrix i) (fun j => (version d x).control j w)
                      _ (fun j => ca j w) (law.drive _ _ _)⟩
  · have init := finite law x.space _ h.2.2.1
    have inc := finite law x.space _ h.2.2.2.1
    have nn := finite law x.space _ h.2.2.2.2
    refine law.mono (law.inter same (law.inter init (law.inter inc nn))) ?_
    rintro w ⟨e,h0,hi,hs⟩ i
    simp only [← e]
    exact ⟨h0 i,fun t ht => ⟨hs i t ht,fun u hu => hi i u t hu.1 hu.2⟩⟩
theorem value (law : Law d) (x : Plan p) (h : (submitted p).feasible d x) :
    (model p).value d (version d x) = (submitted p).value d x := by
  dsimp only [model,submitted]
  apply law.ae_expect
  apply law.mono (retain law x h).2
  intro w e
  simp only [← e,zero_sub,neg_mul]
  rfl
theorem objective (d : Input p) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  dsimp only [model,submitted]
  simp only [zero_sub,neg_mul]
theorem full (d : Input p) (ok : (model p).accepts d) (law : Law d) :
    (∀ y v, Reachable (model p) d y v → Reachable (submitted p) d y v) ∧
    (∀ x v, Reachable (submitted p) d x v → ∃ y, Same d x y ∧ Reachable (model p) d y v) := by
  constructor
  · rintro _ _ ⟨x,h,hy,hv⟩
    exact ⟨x,recover law x h,hy,(objective d x).symm.trans hv⟩
  · rintro y u ⟨x,h,hy,hv⟩
    change x = y at hy
    subst y
    exact ⟨_,retain law x h,_,project ok law x h,rfl,(value law x h).trans hv⟩
theorem separation : ¬ (∀ q, Equivalent (model q) (submitted q)) := by
  intro h
  let q : Parameter := ⟨1,Unit,Unit,ℝ⟩
  let data : Input q := ⟨1,fun _ => 1,fun _ _ => 1,fun _ _ _ _ => 0,fun _ _ => True,
    fun _ _ => True,fun _ => False,fun _ f => f (),fun f => f 0⟩
  let x : Plan q := ⟨(),fun _ _ _ => 0⟩
  refine PlanGraph.candOnly (a := model q) (b := submitted q) data x ?_ ?_ ?_ (h q)
  · norm_num [model,q,data,Fin.forall_fin_succ,Fin.sum_univ_one]
  · dsimp only [submitted]
    norm_num [q,data,x]
  · rintro ⟨z,hz,_,_⟩
    exact (hz.2.1 0 ()).1
end
end ControlPaths
#print axioms ControlPaths.finite
#print axioms ControlPaths.retain
#print axioms ControlPaths.recover
#print axioms ControlPaths.project
#print axioms ControlPaths.value
#print axioms ControlPaths.objective
#print axioms ControlPaths.full
#print axioms ControlPaths.separation

namespace FiniteRenewal
open Classical
noncomputable section
set_option autoImplicit false
def gap (b : Bool) : ℝ := if b then 1/2 else 3/2
/-- Only the first two iid gaps can affect any count by time one, since the
third arrival time is at least 3/2. -/
theorem minGap (a : Bool) : 1/2 ≤ gap a := by cases a <;> norm_num [gap]
theorem admissible :
    (gap true + gap false) / 2 = 1 ∧
    ((gap true)^2 + (gap false)^2) / 2 = 1 + 1/4 := by norm_num [gap]
theorem third (a b c : Bool) : 1 < gap a + gap b + gap c := by
  linarith [minGap a,minGap b,minGap c]
def count (a b : Bool) (t : ℝ) : ℕ :=
  if gap a + gap b ≤ t then 2 else if gap a ≤ t then 1 else 0
theorem past (a b : Bool) : (count a b (1/2) = 1) ↔ a = true := by
  cases a <;> cases b <;> norm_num [count,gap]
theorem nextIncrement (a b : Bool) :
    (count a b 1 - count a b (1/2) = 1) ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> norm_num [count,gap]
variable {W : Type}
def pastEvt (a b : W → Bool) (w : W) := count (a w) (b w) (1/2) = 1
def nextEvt (a b : W → Bool) (w : W) := count (a w) (b w) 1 - count (a w) (b w) (1/2) = 1
/-- Arbitrary other randomness and extra filtration information are allowed. -/
theorem impossible (a b : W → Bool) (prob : (W → Prop) → ℝ)
    (first : prob (fun w => a w = true) = 1/2)
    (iid : prob (fun w => a w = true ∧ b w = true) = 1/4) :
    ¬ ∃ history future : (W → Prop) → Prop,
      history (pastEvt a b) ∧ future (nextEvt a b) ∧
      ∀ A B, history A → future B → prob (fun w => A w ∧ B w) = prob A * prob B := by
  rintro ⟨h,g,ha,hb,ind⟩
  have eq := ind _ _ ha hb
  have inter : (fun w => pastEvt a b w ∧ nextEvt a b w) = (fun w => a w = true ∧ b w = true) := by
    funext w
    simp only [pastEvt,nextEvt,past,nextIncrement,and_self_left]
  rw [inter] at eq
  have ea : pastEvt a b = (fun w => a w = true) := funext fun w => propext (past _ _)
  have eb : nextEvt a b = (fun w => a w = true ∧ b w = true) := funext fun w => propext (nextIncrement _ _)
  rw [ea,eb,iid,first] at eq
  norm_num at eq
/-- Empty service is a feasible finite schedule under the published
constraints for any nonnegative arrival-count path with empty initial queue. -/
theorem idle (arrivals : ℝ → ℕ) (h0 : arrivals 0 = 0) :
    ∃ T I Q : ℝ → ℝ, T 0 = 0 ∧ I 0 = 0 ∧ Q 0 = 0 ∧
      (∀ s t, 0 ≤ s → s ≤ t → 0 ≤ T t - T s ∧ T t - T s ≤ t - s ∧ I s ≤ I t) ∧
      (∀ t, I t = t - T t ∧ Q t = ↑(arrivals t) ∧ 0 ≤ Q t ∧ T t = 0) := by
  refine ⟨fun _ => 0,fun t => t,fun t => ↑(arrivals t),rfl,rfl,by simp [h0],?_,?_⟩
  · intro s t _ h
    simp [h,sub_nonneg.mpr h]
  · intro t
    simp
end
end FiniteRenewal
#print axioms FiniteRenewal.minGap
#print axioms FiniteRenewal.admissible
#print axioms FiniteRenewal.third
#print axioms FiniteRenewal.past
#print axioms FiniteRenewal.nextIncrement
#print axioms FiniteRenewal.impossible
#print axioms FiniteRenewal.idle
