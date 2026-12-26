import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.SetIntegral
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
-- import Mathlib.MeasureTheory.Integral.Bochner
-- import Mathlib.MeasureTheory.Integral.IntegrableOn
-- import Mathlib.Algebra.BigOperators.Fin
-- import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
-- import Mathlib.Analysis.Convex.Topology
-- import Mathlib.Analysis.Convex.Combination
-- import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
-- import Mathlib.MeasureTheory.Integral.SetIntegral
open MeasureTheory
open scoped BigOperators
namespace Blind
abbrev K (p : GParam) := Fin p.nState
abbrev A (p : GParam) := Fin p.nActA
abbrev B (p : GParam) := Fin p.nActB
abbrev J (p : GParam) := A p × B p
abbrev H (p : GParam) := List (J p)
abbrev Ω (p : GParam) := ℕ → K p × J p
abbrev Δ (n : ℕ) := {u : Fin n → ℝ // (∀ i, u i ≥ 0 ∧ u i ≤ 1) ∧ ∑ i, u i = 1}
abbrev Bel (p : GParam) := Δ p.nState
abbrev SA (p : GParam) := H p → Δ p.nActA
abbrev SB (p : GParam) := H p → Δ p.nActB
abbrev ε := {t : ℝ // t > 0}
abbrev Horizon := {n : ℕ // n > 0}
variable {p : GParam}
def hist (a : ℕ → J p) (n : ℕ) : H p :=
  Nat.rec (motive := fun _ => H p) [] (fun t l => l ++ [a t]) n

def label (n : ℕ) (a : ℕ → J p) (k : ℕ → K p) (w : Ω p) : Prop :=
  (w 0).1 = k 0 ∧ ∀ i : Fin n, (w i.val).2 = a i.val ∧ (w i.val.succ).1 = k i.val.succ

def mass (d : GInput p) (b : Bel p) (s : SA p) (r : SB p)
    (n : ℕ) (a : ℕ → J p) (k : ℕ → K p) :=
  b.val (k 0) * ∏ i : Fin n,
    (s (hist a i.val)).val (a i.val).1 * (r (hist a i.val)).val (a i.val).2 *
        d.transition (k i.val) (a i.val).1 (a i.val).2 (k i.val.succ)

def Law (d : GInput p) (b : Bel p) (s : SA p) (r : SB p) (μ : Measure (Ω p)) :=
  ∀ n : Horizon, ∀ (a : ℕ → J p) (k : ℕ → K p),
    (∫ w, if label n.val a k w then (1:ℝ) else 0 ∂μ) = mass d b s r n.val a k

def reward (d : GInput p) (n : ℕ) (w : Ω p) := d.reward (w n).1 (w n).2.1 (w n).2.2
def part (d : GInput p) (m n : ℕ) (a : ℕ → J p) (k : ℕ → K p) (w : Ω p) : ℝ :=
  if label m a k w then ∑ i : Fin n, reward d (m + i.val) w else 0

def changeAt {α : Type} (v : ℕ → α) (m : ℕ) (x : α) : ℕ → α :=
  fun n => if n = m then x else v n

theorem shortHist (a : ℕ → J p) (m : ℕ) (x : J p) (n : ℕ) (h : n ≤ m) :
    hist (changeAt a m x) n = hist a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change hist _ n ++ [_] = hist a n ++ [a n]
    rw [ih (by omega)]
    simp [changeAt,show n ≠ m by omega]

theorem child (a : ℕ → J p) (k : ℕ → K p) (m : ℕ) (x : J p) (j : K p) (w : Ω p) :
    label (m+1) (changeAt a m x) (changeAt k (m+1) j) w ↔
      label m a k w ∧ (w m).2 = x ∧ (w (m+1)).1 = j := by
  unfold label
  rw [Fin.forall_fin_succ']
  have e (i : Fin m) : i.val ≠ m := i.isLt.ne
  simp [changeAt,e,and_assoc]

theorem childMass (d : GInput p) (b : Bel p) (s : SA p) (r : SB p)
    (a : ℕ → J p) (k : ℕ → K p) (m : ℕ) (i : A p) (j : B p) (u : K p) :
    mass d b s r (m+1) (changeAt a m (i,j)) (changeAt k (m+1) u) =
    mass d b s r m a k *
      ((s (hist a m)).val i * (r (hist a m)).val j * d.transition (k m) i j u) := by
  unfold mass
  rw [Fin.prod_univ_castSucc,← mul_assoc]
  congr 1
  · congr 1
    · apply Finset.prod_congr rfl
      intro t _
      have e : t.val ≠ m := t.isLt.ne
      have f : t.val ≠ m+1 := by omega
      simp only [show t.castSucc.val = t.val by rfl, shortHist a m _ t.val t.isLt.le]
      simp [changeAt,e,f]
  · simp only [Fin.val_last, shortHist a m _ m le_rfl]
    simp [changeAt]

theorem measurableLabel (m : ℕ) (a : ℕ → J p) (k : ℕ → K p) :
    MeasurableSet {w | label m a k w} := by
  have hh (i : ℕ) : MeasurableSet {w : Ω p | (w i).1 = k i} :=
    (measurable_pi_apply i).fst (measurableSet_singleton _)
  have ha (i : ℕ) : MeasurableSet {w : Ω p | (w i).2 = a i} :=
    (measurable_pi_apply i).snd (measurableSet_singleton _)
  simp only [label,Set.setOf_and,Set.setOf_forall]
  exact (hh 0).inter (MeasurableSet.iInter (fun i => (ha i.val).inter (hh i.val.succ)))

def E {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (v : ℝ) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = v
namespace E
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {u v : ℝ}
theorem add (a : E μ f u) (b : E μ g v) : E μ (fun x => f x + g x) (u+v) :=
  ⟨a.1.add b.1,by rw [integral_add a.1 b.1,a.2,b.2]⟩
theorem mul (a : E μ f u) (c : ℝ) : E μ (fun x => c * f x) (c*u) :=
  ⟨a.1.const_mul c,by rw [integral_mul_left,a.2]⟩
theorem sum {ι : Type} [Fintype ι] {g : ι → X → ℝ} {z : ι → ℝ}
    (e : ∀ i, E μ (g i) (z i)) :
    E μ (fun x => ∑ i, g i x) (∑ i, z i) :=
  ⟨integrable_finset_sum _ (fun i _ => (e i).1),
   by rw [integral_finset_sum _ (fun i _ => (e i).1)]
      exact Finset.sum_congr rfl (fun i _ => (e i).2)⟩
theorem eq (a : E μ f u) (hf : ∀ x, f x = g x) (hu : u = v) : E μ g v :=
  (funext hf : f = g) ▸ hu ▸ a
end E

theorem indMoment (d : GInput p) (b : Bel p) (s : SA p) (r : SB p)
    (μ : Measure (Ω p)) [IsFiniteMeasure μ] (law : Law d b s r μ)
    (n : ℕ) (a : ℕ → J p) (k : ℕ → K p) :
    E μ (fun w => if label (n+1) a k w then (1:ℝ) else 0) (mass d b s r (n+1) a k) := by
  refine ⟨?_,law ⟨n+1,Nat.succ_pos n⟩ a k⟩
  have h := (integrable_const (μ := μ) (1:ℝ)).indicator (measurableLabel (n+1) a k)
  simpa only [Set.indicator,Set.mem_setOf_eq] using h

def back (d : GInput p) (s : p.Hist → A p → ℝ) (r : p.Hist → B p → ℝ) (n : ℕ) :
    p.Hist → K p → ℝ :=
  Nat.rec (motive := fun _ => p.Hist → K p → ℝ) (fun _ _ => 0)
    (fun _ cont h k => ∑ i, ∑ j, (s h i * r h j) * (d.reward k i j +
      ∑ u, d.transition k i j u * cont (d.appendPair h i j) u)) n

def encode (d : GInput p) (l : H p) := l.foldl (fun h z => d.appendPair h z.1 z.2) d.emptyHist

theorem step (d : GInput p) (l : H p) (i : A p) (j : B p) :
    encode d (l ++ [(i,j)]) = d.appendPair (encode d l) i j := by
  simp [encode,List.foldl_append]

theorem mark (d : GInput p) (a : ℕ → J p) (m : ℕ) (i : A p) (j : B p) :
    encode d (hist (changeAt a m (i,j)) (m+1)) =
      d.appendPair (encode d (hist a m)) i j := by
  change encode d (hist (changeAt a m (i,j)) m ++ [changeAt a m (i,j) m]) = _
  rw [shortHist _ _ _ _ le_rfl,show changeAt a m (i,j) m = (i,j) by simp [changeAt],step]

theorem reduce (d : GInput p) (k : K p) (i : A p) (j : B p) (a b c : ℝ) (v : K p → ℝ)
    (ht : ∑ u, d.transition k i j u = 1) :
    (∑ u, (d.reward k i j * (a * (b*c*d.transition k i j u)) +
           a * (b*c*d.transition k i j u) * v u)) =
      a * (b*c * (d.reward k i j + ∑ u, d.transition k i j u * v u)) := by
  calc
    _ = ∑ u, ((a*(b*c)*d.reward k i j) * d.transition k i j u +
          (a*(b*c)) * (d.transition k i j u * v u)) := by
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,ht];ring

theorem filteredStep (d : GInput p) (b : Bel p) (s : SA p) (r : SB p)
    (μ : Measure (Ω p)) [IsFiniteMeasure μ] (law : Law d b s r μ)
    (ht : ∀ k i j, ∑ u, d.transition k i j u = 1)
    (σ : p.Hist → A p → ℝ) (π : p.Hist → B p → ℝ)
    (hs : ∀ h i, (s h).val i = σ (encode d h) i)
    (hr : ∀ h j, (r h).val j = π (encode d h) j)
    (n m : ℕ) (a : ℕ → J p) (k : ℕ → K p) :
    E μ (part d m n a k) (mass d b s r m a k * back d σ π n (encode d (hist a m)) (k m)) := by
  induction n generalizing m a k with
  | zero =>
    change E μ _ (_ * 0)
    rw [show part d m 0 a k = fun _ => 0 by funext w; simp [part]]
    simp [E]
  | succ n ih =>
    have all := E.sum (fun i : A p => E.sum (fun j : B p => E.sum (fun u : K p =>
      ((indMoment d b s r μ law m (changeAt a m (i,j)) (changeAt k (m+1) u)).mul
        (d.reward (k m) i j)).add
      (ih (m+1) (changeAt a m (i,j)) (changeAt k (m+1) u)))))
    apply all.eq
    · intro w
      have lab : ∀ i j u,
          label (m+1) (changeAt a m (i,j)) (changeAt k (m+1) u) w ↔
            label m a k w ∧ (w m).2.1 = i ∧ (w m).2.2 = j ∧ (w (m+1)).1 = u := by
        intro i j u
        rw [child,Prod.ext_iff,and_assoc]
      by_cases he : label m a k w
      · have e : (w m).1 = k m := by
          cases m with
          | zero => exact he.1
          | succ t => exact (he.2 (Fin.last t)).2
        have dis (t : Fin n) : m + t.val.succ = m+1+t.val := by omega
        simp only [part,lab,he,true_and,if_true]
        rw [Finset.sum_eq_single (w m).2.1]
        · rw [Finset.sum_eq_single (w m).2.2]
          · rw [Finset.sum_eq_single (w (m+1)).1]
            · rw [Fin.sum_univ_succ]
              simp only [reward,e,if_true,and_self,mul_one,Fin.val_zero,Nat.add_zero,
                Fin.val_succ,dis]
            · intro u _ hu
              simp [Ne.symm hu]
            · simp
          · intro j _ hj
            simp [Ne.symm hj]
          · simp
        · intro i _ hi
          simp [Ne.symm hi]
        · simp
      · simp [part,lab,he]
    · let Hm := encode d (hist a m)
      change _ = mass d b s r m a k * (∑ i, ∑ j, (σ Hm i * π Hm j) *
        (d.reward (k m) i j + ∑ u, d.transition (k m) i j u * back d σ π n (d.appendPair Hm i j) u))
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [childMass,mark,hs,hr,show ∀ u, changeAt k (m+1) u (m+1) = u by
        intro u; simp [changeAt]]
      exact reduce d (k m) i j _ _ _ _ (ht _ _ _)

def avg (d : GInput p) (σ : p.Hist → A p → ℝ) (π : p.Hist → B p → ℝ) (n : ℕ) :=
  (∑ k, d.initial k * back d σ π n d.emptyHist k) / (n:ℝ)
def integralPay (d : GInput p) (μ : Measure (Ω p)) (n : ℕ) :=
  ∫ w, (∑ t : Fin n, reward d t.val w) / (n:ℝ) ∂μ

theorem recursion (d : GInput p) (hd : (gold p).accepts d) (b : Bel p) (hb : b.val = d.initial)
    (s : SA p) (r : SB p) (μ : Measure (Ω p)) [IsFiniteMeasure μ] (law : Law d b s r μ)
    (σ : p.Hist → A p → ℝ) (π : p.Hist → B p → ℝ)
    (hs : ∀ h i, (s h).val i = σ (encode d h) i)
    (hr : ∀ h j, (r h).val j = π (encode d h) j)
    (n : ℕ) : integralPay d μ n = avg d σ π n := by
  let z : J p := (⟨0,hd.1.2.1⟩,⟨0,hd.1.2.2⟩)
  have all := E.sum (fun k : K p => filteredStep d b s r μ law
    (fun u i j => (hd.2.2.2.2.2.1 u i j).1.2) σ π hs hr n 0 (fun _ => z) (fun _ => k))
  have result : E μ (fun w => ∑ t : Fin n, reward d t.val w)
      (∑ k, d.initial k * back d σ π n d.emptyHist k) := by
    apply all.eq
    · intro w
      rw [Finset.sum_eq_single (w 0).1]
      · simp [part,label]
      · intro i _ hi
        simp [part,label,Ne.symm hi]
      · simp
    · simp [mass,hb,hist,encode]
  unfold integralPay avg
  rw [integral_div,result.2]

theorem uniqueHist (d : GInput p) (hd : (gold p).accepts d) :
    Function.Injective (encode d) := by
  have he := hd.2.2.1
  have hj := hd.2.2.2.1
  intro l l' e
  induction l using List.reverseRecOn generalizing l' with
  | nil =>
    cases l' using List.reverseRecOn with
    | nil => rfl
    | append_singleton l x =>
      obtain ⟨i,j⟩ := x
      rw [step] at e
      exact (he _ _ _ e.symm).elim
  | append_singleton l x ih =>
    obtain ⟨i,j⟩ := x
    rw [step] at e
    cases l' using List.reverseRecOn with
    | nil => exact (he _ _ _ e).elim
    | append_singleton l' x' =>
      obtain ⟨i',j'⟩ := x'
      rw [step] at e
      obtain ⟨a,b,c⟩ := hj _ _ _ _ _ _ e
      rw [ih a,b,c]

def simplex {n : ℕ} (f : Fin n → ℝ) (h : (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1) : Δ n :=
  ⟨f,fun i => ⟨h.1 i,(Finset.single_le_sum (f := f) (fun i _ => h.1 i)
    (Finset.mem_univ i)).trans_eq h.2⟩,h.2⟩
def prior (d : GInput p) (hd : (gold p).accepts d) : Bel p :=
  simplex d.initial hd.2.1

def public (d : GInput p) (hd : (gold p).accepts d)
    (x : (submitted p).Raw d) : GPlan p := ⟨x.1 (prior d hd)⟩

theorem observed (d : GInput p) (hd : (gold p).accepts d)
    (x : (submitted p).Raw d) :
    (submitted p).observe d x = public d hd x ∧
    (submitted p).value d x = (public d hd x).uniformValue := by
  have e : {v : ℝ | ∃ b : Bel p, b.val = d.initial ∧ v = x.1 b} =
      {x.1 (prior d hd)} := by
    ext v
    constructor
    · rintro ⟨b,hb,rfl⟩
      have eq : b = prior d hd := Subtype.ext hb
      rw [eq]
      rfl
    · rintro rfl
      exact ⟨prior d hd,rfl,rfl⟩
  have val : (submitted p).value d x = (public d hd x).uniformValue := by
    change sSup {v : ℝ | ∃ b : Bel p, b.val = d.initial ∧ v = x.1 b} = x.1 (prior d hd)
    rw [e,csSup_singleton]
  exact ⟨congrArg (WholeReference.Plan.mk) val,val⟩

theorem sound (d : GInput p) (hd : (gold p).accepts d)
    (x : (submitted p).Raw d) (hx : (submitted p).feasible d x) :
    (gold p).feasible d (public d hd x) := by
  let b := prior d hd
  obtain ⟨μ,law,rest⟩ := hx.2 b
  have calcPay (s : SA p) (r : SB p) (σ : p.Hist → A p → ℝ) (π : p.Hist → B p → ℝ)
      (hs : ∀ h i, (s h).val i = σ (encode d h) i)
      (hr : ∀ h j, (r h).val j = π (encode d h) j) (n : ℕ) :
      integralPay d (μ s r) n = avg d σ π n := by
    have prob : μ s r Set.univ = 1 := (law s r).1
    letI : IsFiniteMeasure (μ s r) := ⟨by rw [prob]; exact ENNReal.one_lt_top⟩
    apply recursion d hd b rfl s r _ _ σ π hs hr n
    intro m a k
    have e := ((law s r).2 m a).1 k
    simp only [div_one] at e
    refine Eq.trans ?_ e
    apply congrArg (fun f : Ω p → ℝ => ∫ w, f w ∂μ s r)
    funext w
    by_cases he : label m.val a k w
    · simp only [label] at he ⊢
      simp [he]
    · simp only [label] at he ⊢
      simp [he]
  refine ⟨hx.1 b ⟨1,zero_lt_one⟩,?_⟩
  intro t ht
  let e : ε := ⟨t,ht⟩
  let decoder := Function.invFun (encode d)
  have undo : ∀ h, decoder (encode d h) = h := Function.leftInverse_invFun (uniqueHist d hd)
  let s : SA p := x.2.1 b e
  let r : SB p := x.2.2.1 b e
  let L : Horizon := x.2.2.2 b e
  let σ := fun h => (s (decoder h)).val
  let π := fun h => (r (decoder h)).val
  refine ⟨σ,π,L.val,fun h => ⟨fun i => ((s (decoder h)).property.1 i).1,
    (s (decoder h)).property.2⟩,fun h => ⟨fun j => ((r (decoder h)).property.1 j).1,
    (r (decoder h)).property.2⟩,L.property,?_⟩
  intro n hn
  have pos := lt_of_lt_of_le L.property hn
  have upperLower := rest.2 e ⟨n,pos⟩ hn
  constructor
  · intro π' hπ
    let r' : SB p := fun h => simplex (π' (encode d h)) (hπ _)
    have eq := calcPay s r' σ π' (fun h i => by simp [σ,undo]) (fun _ _ => rfl) n
    change avg d σ π' n ≥ x.1 b - t
    rw [←eq]
    exact upperLower.1 r'
  · intro σ' hσ
    let s' : SA p := fun h => simplex (σ' (encode d h)) (hσ _)
    have eq := calcPay s' r σ' π (fun _ _ => rfl) (fun h j => by simp [π,undo]) n
    change avg d σ' π n ≤ x.1 b + t
    rw [←eq]
    exact upperLower.2 s'

theorem compare (d : GInput p) (x y : GPlan p)
    (hx : (gold p).feasible d x) (hy : (gold p).feasible d y) :
    x.uniformValue ≤ y.uniformValue := by
  by_contra bad
  let e := (x.uniformValue-y.uniformValue)/3
  have pos : e > 0 := by dsimp [e]; linarith
  obtain ⟨s,_,l,hs,_,_,low⟩ := hx.2 e pos
  obtain ⟨_,r,k,_,hr,_,high⟩ := hy.2 e pos
  have a : avg d s r (max l k) ≥ x.uniformValue-e :=
    (low _ (le_max_left _ _)).1 r hr
  have b : avg d s r (max l k) ≤ y.uniformValue+e :=
    (high _ (le_max_right _ _)).2 s hs
  dsimp [e] at a b
  linarith

theorem unique (d : GInput p) (x y : GPlan p)
    (hx : (gold p).feasible d x) (hy : (gold p).feasible d y) :
    x = y := by
  have e := le_antisymm (compare d x y hx hy) (compare d y x hy hx)
  cases x; cases y; exact congrArg WholeReference.Plan.mk e
end Blind
open Blind

/-- Exact remaining existence obligation. The submitted game includes a
    family for every initial prior. If this family exists, every feasible
    decision has the same public value, including for the given prior. -/
theorem oldReduction (p : GParam) :
    PlanGraph.Equivalent (gold p) (submitted p) ↔
    ∀ d, (gold p).accepts d → (∃ x, (gold p).feasible d x) →
      ∃ y, (submitted p).feasible d y := by
  constructor
  · rintro h d hd ⟨x,hx⟩
    obtain ⟨y,hy,_,_⟩ := (h.2 d hd _ _).mp ⟨x,hx,rfl,rfl⟩
    exact ⟨y,hy⟩
  · intro existsFamily
    apply PlanGraph.equivalentOfTransfers (a := gold p) (b := submitted p) rfl
    · intro d hd x hx
      obtain ⟨y,hy⟩ := existsFamily d hd ⟨x,hx⟩
      have eq : public d hd y = x := Blind.unique d _ x (sound d hd y hy) hx
      exact ⟨y,hy,(observed d hd y).1.trans eq,(observed d hd y).2.trans
        (congrArg WholeReference.Plan.uniformValue eq)⟩
    · intro d hd x hx
      exact ⟨public d hd x,sound d hd x hx,(observed d hd x).1.symm,(observed d hd x).2.symm⟩

namespace Blind
variable {p : GParam}
open Set
/-- Finite-horizon mixed strategy minimax and best responses.
    These statements concern a single finite game, no limiting value. -/
structure Saddle {S R : Type} (u : S → R → ℝ) : Prop where
  rows : ∀ s, ∃ r, ∀ r', u s r ≤ u s r'
  cols : ∀ r, ∃ s, ∀ s', u s' r ≤ u s r
  pair : ∃ a b, (0 ≤ u a b ∧ u a b ≤ 1) ∧ (∀ r, u a b ≤ u a r) ∧ (∀ s, u s b ≤ u a b)

theorem finiteRows {S R : Type} (u : S → R → ℝ) (h : Saddle u) :
    ∃ v : ℝ, (v ≥ 0 ∧ v ≤ 1) ∧
      v = sSup (range fun s => sInf (range fun r => u s r)) ∧
      v = sInf (range fun r => sSup (range fun s => u s r)) ∧
      (∀ s, ∃ r, u s r = sInf (range fun r' => u s r')) ∧
      (∀ r, ∃ s, u s r = sSup (range fun s' => u s' r)) ∧
      (∃ s, v = sInf (range fun r => u s r)) ∧
      (∃ r, v = sSup (range fun s => u s r)) := by
  obtain ⟨a,b,box,lo,hi⟩ := h.pair
  have low (s : S) (r : R) (hr : ∀ k, u s r ≤ u s k) :
      sInf (range (fun k => u s k)) = u s r := by
    apply IsLeast.csInf_eq
    refine ⟨⟨r,rfl⟩,?_⟩
    rintro _ ⟨k,rfl⟩
    exact hr k
  have high (s : S) (r : R) (hs : ∀ k, u k r ≤ u s r) :
      sSup (range (fun k => u k r)) = u s r := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨s,rfl⟩,?_⟩
    rintro _ ⟨k,rfl⟩
    exact hs k
  refine ⟨u a b,box,?_,?_,?_,?_,⟨a,(low a b lo).symm⟩,⟨b,(high a b hi).symm⟩⟩
  · symm
    apply IsGreatest.csSup_eq
    refine ⟨⟨a,low a b lo⟩,?_⟩
    rintro _ ⟨s,rfl⟩
    obtain ⟨r,hr⟩ := h.rows s
    dsimp only
    rw [low s r hr]
    exact (hr b).trans (hi s)
  · symm
    apply IsLeast.csInf_eq
    refine ⟨⟨b,high a b hi⟩,?_⟩
    rintro _ ⟨r,rfl⟩
    obtain ⟨s,hs⟩ := h.cols r
    dsimp only
    rw [high s r hs]
    exact (lo r).trans (hs a)
  · intro s
    obtain ⟨r,hr⟩ := h.rows s
    exact ⟨r,(low s r hr).symm⟩
  · intro r
    obtain ⟨s,hs⟩ := h.cols r
    exact ⟨s,(high s r hs).symm⟩

def atPrior (d : GInput p) (b : Bel p) : GInput p := {d with initial := b.val}
theorem legalPrior (d : GInput p) (hd : (gold p).accepts d) (b : Bel p) :
    (gold p).accepts (atPrior d b) :=
  ⟨hd.1,⟨fun k => (b.property.1 k).1,b.property.2⟩,hd.2.2⟩

/-- The path measure representation is supplied by the rules of a
    stochastic game, for every pair of policies, independently of the
    uniform value or its witnesses. -/
def process (d : GInput p) (b : Bel p) (s : SA p) (r : SB p) (μ : Measure (Ω p)) : Prop :=
  μ (setOf (fun _ => True)) = 1 ∧ ∀ n : Horizon, ∀ a : ℕ → J p,
    (∀ k : ℕ → K p, (∫ w, if (w 0).1 = k 0 ∧ ∀ i : Fin n.val,
      (w i.val).2 = a i.val ∧ (w i.val.succ).1 = k i.val.succ then
        (1:ℝ)/1 else (0:ℝ)/1 ∂μ) = mass d b s r n.val a k) ∧
    (∫ w, if hist (fun t => (w t).2) n.val.pred = hist a n.val.pred then
        (1:ℝ)/1 else (0:ℝ)/1 ∂μ) = ∏ i : Fin n.val.pred,
      (s (hist a i.val)).val (a i.val).1 * (r (hist a i.val)).val (a i.val).2

def FiniteFacts (d : GInput p) :=
  ∀ b : Bel p, ∃ μ : SA p → SB p → Measure (Ω p),
    (∀ s r, process d b s r (μ s r)) ∧
    ∀ n : Horizon, Saddle (fun s r => integralPay d (μ s r) n.val)

def toList {n : ℕ} (d : GInput p) (f : p.Hist → Fin n → ℝ)
    (h : ∀ l, (∀ i, 0 ≤ f l i) ∧ ∑ i, f l i = 1) :=
  fun l : H p => simplex (f (encode d l)) (h _)

theorem family (d : GInput p) (hd : (gold p).accepts d)
    (facts : FiniteFacts d)
    (hu : ∀ b, ∃ x, (gold p).feasible (atPrior d b) x) :
    ∃ y, (submitted p).feasible d y := by
  let x := fun b => Classical.choose (hu b)
  have ok : ∀ b, (gold p).feasible (atPrior d b) (x b) :=
    fun b => Classical.choose_spec (hu b)
  let σ := fun b (e : ε) => Classical.choose ((ok b).2 e.val e.property)
  let π := fun b (e : ε) => Classical.choose (Classical.choose_spec ((ok b).2 e.val e.property))
  let L := fun b (e : ε) => Classical.choose
      (Classical.choose_spec (Classical.choose_spec ((ok b).2 e.val e.property)))
  have cert := fun b (e : ε) => Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec ((ok b).2 e.val e.property)))
  let s := fun b e => toList d (σ b e) (cert b e).1
  let r := fun b e => toList d (π b e) (cert b e).2.1
  let n := fun b e => (⟨L b e,(cert b e).2.2.1⟩ : Horizon)
  refine ⟨⟨fun b => (x b).uniformValue,s,r,n⟩,fun b _ => (ok b).1,?_⟩
  intro b
  obtain ⟨μ,law,finite⟩ := facts b
  refine ⟨μ,law,fun u => finiteRows _ (finite u),?_⟩
  have conv (i : SA p) (j : SB p) (a : p.Hist → A p → ℝ) (q : p.Hist → B p → ℝ)
      (ha : ∀ h k, (i h).val k = a (encode d h) k)
      (hq : ∀ h k, (j h).val k = q (encode d h) k) (t : ℕ) :
      integralPay d (μ i j) t = avg (atPrior d b) a q t := by
    have prob : μ i j Set.univ = 1 := (law i j).1
    letI : IsFiniteMeasure (μ i j) := ⟨by rw [prob]; exact ENNReal.one_lt_top⟩
    apply recursion (atPrior d b) (legalPrior d hd b) b rfl i j _ _ a q ha hq t
    intro m act k
    have u := ((law i j).2 m act).1 k
    simp only [div_one] at u
    refine Eq.trans ?_ u
    apply congrArg (fun f : Ω p → ℝ => ∫ w, f w ∂μ i j)
    funext w
    by_cases he : label m.val act k w <;> simp only [label] at he ⊢ <;> simp [he]
  intro e t ht
  have bounds := (cert b e).2.2.2 t.val ht
  let decoder := Function.invFun (encode d)
  have undo : ∀ h, decoder (encode d h) = h := Function.leftInverse_invFun (uniqueHist d hd)
  constructor
  · intro j
    let q := fun h => (j (decoder h)).val
    have eq := conv (s b e) j (σ b e) q (fun _ _ => rfl) (fun h k => by simp [q,undo]) t.val
    change integralPay d (μ (s b e) j) t.val ≥ (x b).uniformValue - e.val
    rw [eq]
    exact bounds.1 q (fun h => ⟨fun k => ((j (decoder h)).property.1 k).1,
      (j (decoder h)).property.2⟩)
  · intro i
    let a := fun h => (i (decoder h)).val
    have eq := conv i (r b e) a (π b e) (fun h k => by simp [a,undo]) (fun _ _ => rfl) t.val
    change integralPay d (μ i (r b e)) t.val ≤ (x b).uniformValue + e.val
    rw [eq]
    exact bounds.2 a (fun h => ⟨fun k => ((i (decoder h)).property.1 k).1,
      (i (decoder h)).property.2⟩)

theorem underTheorems (p : GParam)
    (finite : ∀ d, (gold p).accepts d → FiniteFacts d)
    (uniform : ∀ d, (gold p).accepts d → ∃ x, (gold p).feasible d x) :
    PlanGraph.Equivalent (gold p) (submitted p) := by
  apply (oldReduction p).mpr
  intro d hd _
  exact family d hd (finite d hd) (fun b => uniform _ (legalPrior d hd b))
end Blind

namespace Blind
variable {p : GParam}
def lot {n : ℕ} (z : Fin n → ℝ) : Prop := (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1
def chooseValid {n : ℕ} (f : p.Hist → Fin n → ℝ) : Prop := ∀ h, lot (f h)
def mix (d : GInput p) (a : ℕ → A p) (b : ℕ → B p) (m : ℕ) : K p → K p → ℝ :=
  Nat.rec (motive := fun _ => K p → K p → ℝ)
    (fun k u => if k = u then 1 else 0)
    (fun t x k u => ∑ v, x k v * d.transition v (a t) (b t) u) m

theorem weightedBound {n : ℕ} (z f : Fin n → ℝ) (L U : ℝ) (hz : lot z)
    (h : ∀ i, L ≤ f i ∧ f i ≤ U) :
    L ≤ ∑ i, z i * f i ∧ ∑ i, z i * f i ≤ U := by
  constructor
  · calc
      L = (∑ i, z i * L) := by rw [← Finset.sum_mul,hz.2,one_mul]
      _ ≤ _ := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).1 (hz.1 i))
  · calc
      _ ≤ (∑ i, z i * U) := Finset.sum_le_sum
        (fun i _ => mul_le_mul_of_nonneg_left (h i).2 (hz.1 i))
      _ = U := by rw [← Finset.sum_mul,hz.2,one_mul]

theorem weightedSpan {n : ℕ} (z z' f : Fin n → ℝ) (L : ℝ) (hz : lot z) (hz' : lot z')
    (h : ∀ i j, f i - f j ≤ L) :
    (∑ i, z i * f i) - (∑ j, z' j * f j) ≤ L := by
  have hh (i : Fin n) : f i ≤ L + ∑ j, z' j * f j := by
    have h1 : f i - L ≤ ∑ j, z' j * f j := by
      calc
        _ = ∑ j, z' j * (f i - L) := by rw [← Finset.sum_mul,hz'.2,one_mul]
        _ ≤ _ := Finset.sum_le_sum (fun j _ =>
          mul_le_mul_of_nonneg_left (by linarith [h i j]) (hz'.1 j))
    linarith
  rw [sub_le_iff_le_add]
  calc
    _ ≤ ∑ i, z i * (L + ∑ j, z' j * f j) := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hh i) (hz.1 i))
    _ = _ := by rw [← Finset.sum_mul,hz.2,one_mul]

theorem mixLot (d : GInput p) (hd : (gold p).accepts d) (a : ℕ → A p)
    (b : ℕ → B p) (m : ℕ) (k : K p) : lot (mix d a b m k) := by
  induction m with
  | zero =>
    constructor
    · intro i
      change 0 ≤ if k = i then (1:ℝ) else 0
      split <;> norm_num
    · simp [mix]
  | succ m ih =>
    change lot (fun u => ∑ v, mix d a b m k v * d.transition v (a m) (b m) u)
    have ht := hd.2.2.2.2.2.1
    constructor
    · exact fun i => Finset.sum_nonneg (fun v _ => mul_nonneg (ih.1 v) ((ht v _ _).1.1 i))
    · rw [Finset.sum_comm]
      simpa only [← Finset.mul_sum,fun v => (ht v (a m) (b m)).1.2,mul_one] using ih.2

theorem pairBound (z : A p → ℝ) (z' : B p → ℝ) (f : A p → B p → ℝ) (L U : ℝ)
    (hz : lot z) (hz' : lot z') (h : ∀ i j, L ≤ f i j ∧ f i j ≤ U) :
    L ≤ (∑ i, ∑ j, z i * z' j * f i j) ∧ (∑ i, ∑ j, z i * z' j * f i j) ≤ U := by
  have h0 := weightedBound z (fun i => ∑ j, z' j * f i j) L U hz
    (fun i => weightedBound z' _ L U hz' (h i))
  simpa only [Finset.mul_sum, mul_assoc] using h0

theorem backBound (d : GInput p) (hd : (gold p).accepts d)
    (σ : p.Hist → A p → ℝ) (π : p.Hist → B p → ℝ)
    (hs : chooseValid (p:=p) σ) (hr : chooseValid (p:=p) π)
    (n : ℕ) (h : p.Hist) (k : K p) :
    0 ≤ back d σ π n h k ∧ back d σ π n h k ≤ n := by
  induction n generalizing h k with
  | zero => change 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ (↑(0:ℕ):ℝ);norm_num
  | succ m ih =>
    let f := fun i j => d.reward k i j +
      ∑ u, d.transition k i j u * back d σ π m (d.appendPair h i j) u
    apply pairBound (p:=p) (σ h) (π h) f 0 (↑(m+1:ℕ):ℝ) (hs h) (hr h)
    intro i j
    have ht := hd.2.2.2.2.2.1 k i j
    have v := weightedBound (d.transition k i j) (back d σ π m (d.appendPair h i j))
      0 m ht.1 (ih _)
    dsimp only [f]
    rw [Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [ht.2.1,ht.2.2]

def spanCost (d : GInput p) (a : ℕ → A p) (b : ℕ → B p)
    (σ : p.Hist → A p → ℝ) (π : p.Hist → B p → ℝ)
    (m n : ℕ) (k : K p) (h : p.Hist) : ℝ :=
  ∑ u, mix d a b m k u * back d σ π n h u

def oneStep (d : GInput p) (a : ℕ → A p) (b : ℕ → B p)
    (σ : p.Hist → A p → ℝ) (π : p.Hist → B p → ℝ)
    (m n : ℕ) (k : K p) (h : p.Hist) (i : A p) (j : B p) :=
  (∑ u, mix d a b m k u * d.reward u i j) +
    spanCost d (changeAt a m i) (changeAt b m j) σ π (m+1) n k (d.appendPair h i j)

theorem prefixMix (d : GInput p) (a : ℕ → A p) (b : ℕ → B p)
    (m : ℕ) (i : A p) (j : B p) (k : K p) (t : ℕ) (ht : t ≤ m) :
    mix d (changeAt a m i) (changeAt b m j) t k = mix d a b t k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext u
    change (∑ v, mix d (changeAt a m i) (changeAt b m j) t k v *
      d.transition v (changeAt a m i t) (changeAt b m j t) u) =
      ∑ v, mix d a b t k v * d.transition v (a t) (b t) u
    rw [ih (by omega)]
    simp [changeAt,show t ≠ m by omega]

theorem current (d : GInput p) (a : ℕ → A p) (b : ℕ → B p)
    (σ : p.Hist → A p → ℝ) (π : p.Hist → B p → ℝ)
    (m n : ℕ) (k : K p) (h : p.Hist) (i : A p) (j : B p) :
    oneStep d a b σ π m n k h i j =
      ∑ u, mix d a b m k u * (d.reward u i j +
        ∑ v, d.transition u i j v * back d σ π n (d.appendPair h i j) v) := by
  have move (v : K p) :
      mix d (changeAt a m i) (changeAt b m j) (m+1) k v =
      ∑ u, mix d a b m k u * d.transition u i j v := by
    change (∑ u, mix d (changeAt a m i) (changeAt b m j) m k u *
      d.transition u (changeAt a m i m) (changeAt b m j m) v) = _
    rw [prefixMix _ _ _ _ _ _ _ _ le_rfl]
    simp [changeAt]
  unfold oneStep spanCost
  simp only [move,mul_add,Finset.sum_add_distrib]
  congr 1
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem iterate (d : GInput p) (a : ℕ → A p) (b : ℕ → B p)
    (σ : p.Hist → A p → ℝ) (π : p.Hist → B p → ℝ)
    (m n : ℕ) (k : K p) (h : p.Hist) :
    spanCost d a b σ π m (n+1) k h =
    ∑ i, ∑ j, (σ h i * π h j) * oneStep d a b σ π m n k h i j := by
  let v := fun u i j => d.reward u i j + ∑ l, d.transition u i j l *
    back d σ π n (d.appendPair h i j) l
  change (∑ u, mix d a b m k u * (∑ i, ∑ j, σ h i * π h j * v u i j)) = _
  simp only [current,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro u _
  simp only [v,Finset.mul_sum]
  ring

theorem pairUpper (z : A p → ℝ) (z' : B p → ℝ) (f g : A p → B p → ℝ) (L : ℝ)
    (hz : lot z) (hz' : lot z') (h : ∀ i j, f i j - g i j ≤ L) :
    (∑ i, ∑ j, z i * z' j * f i j) - (∑ i, ∑ j, z i * z' j * g i j) ≤ L := by
  calc
    _ ≤ ∑ i, ∑ j, z i * z' j * L := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hz.1 i) (hz'.1 j))
    _ = L := by simp only [← Finset.sum_mul,← Finset.mul_sum,hz.2,hz'.2,mul_one,one_mul]

def close (d : GInput p) (N : ℕ) (δ : ℝ) : Prop :=
  ∀ m, m ≥ N → ∀ a b k l, ∑ u, |mix d a b m k u - mix d a b m l u| ≤ 2 * δ

theorem rangeBound (d : GInput p) (hd : (gold p).accepts d)
    (N : ℕ) (δ : ℝ) (hdp : 0 < δ) (hc : close d N δ)
    (σ : p.Hist → A p → ℝ) (π : p.Hist → B p → ℝ)
    (hs : chooseValid (p:=p) σ) (hr : chooseValid (p:=p) π)
    (n m : ℕ) (a : ℕ → A p) (b : ℕ → B p) (h : p.Hist) (k l : K p) :
    spanCost d a b σ π m n k h - spanCost d a b σ π m n l h ≤
      (↑(N-m:ℕ):ℝ) + 2*δ*n := by
  induction n generalizing m a b h with
  | zero =>
    have zero (u : K p) : back d σ π 0 h u = 0 := rfl
    simp [spanCost,zero]
  | succ n ih =>
    by_cases hm : N ≤ m
    · have he := hc m hm a b k l
      rw [Nat.sub_eq_zero_of_le hm,Nat.cast_zero,zero_add]
      unfold spanCost
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ u, |mix d a b m k u - mix d a b m l u| * (↑(n+1:ℕ):ℝ) := by
          apply Finset.sum_le_sum
          intro u _
          rw [← sub_mul]
          have hu := backBound d hd σ π hs hr (n+1) h u
          exact mul_le_mul (le_abs_self _) hu.2 hu.1 (abs_nonneg _)
        _ ≤ _ := by rw [← Finset.sum_mul];exact mul_le_mul_of_nonneg_right he (by positivity)
    · rw [iterate,iterate]
      apply pairUpper (p:=p) _ _ _ _ _ (hs h) (hr h)
      intro i j
      have hq (u : K p) := weightedBound (mix d a b m u) (fun v => d.reward v i j) 0 1
        (mixLot d hd a b m u) (fun v => (hd.2.2.2.2.2.1 v i j).2)
      have e := ih (m+1) (changeAt a m i) (changeAt b m j) (d.appendPair h i j)
      have cnt : N-m = N-(m+1)+1 := by omega
      rw [cnt,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
      unfold oneStep
      linarith [(hq k).2,(hq l).1]

theorem perturb (d : GInput p) (hd : (gold p).accepts d)
    (N : ℕ) (t : ℝ) (ht : 0 < t) (hc : close d N (t/8))
    (σ : p.Hist → A p → ℝ) (π : p.Hist → B p → ℝ)
    (hs : chooseValid (p:=p) σ) (hr : chooseValid (p:=p) π)
    (n : ℕ) (hn : 0 < n) (large : 4*(N:ℝ)/t ≤ n) (b c : Bel p) :
    avg (atPrior d b) σ π n - avg (atPrior d c) σ π n ≤ t/2 := by
  let a := fun _ : ℕ => (⟨0,hd.1.2.1⟩ : A p)
  let j := fun _ : ℕ => (⟨0,hd.1.2.2⟩ : B p)
  have e (k l : K p) :
      back d σ π n d.emptyHist k - back d σ π n d.emptyHist l ≤
      ↑N + 2*(t/8)*n := by
    have h := rangeBound d hd N _ (by positivity) hc σ π hs hr n 0 a j d.emptyHist k l
    simpa [spanCost,mix] using h
  have w := weightedSpan b.val c.val (back d σ π n d.emptyHist) _
    ⟨fun i => (b.property.1 i).1,b.property.2⟩ ⟨fun i => (c.property.1 i).1,c.property.2⟩ e
  change (∑ k, b.val k * back d σ π n d.emptyHist k)/(n:ℝ) -
    (∑ k, c.val k * back d σ π n d.emptyHist k)/(n:ℝ) ≤ t/2
  rw [← sub_div,div_le_iff (by exact_mod_cast hn : (0:ℝ) < n)]
  exact w.trans (by linarith [(div_le_iff ht).mp large])

/-- The same uniform value works at every prior. The finite threshold
    is chosen only from the tolerance and the existing witnesses, before
    either opponent or the evaluation horizon is selected. -/
theorem everyPrior (d : GInput p) (hd : (gold p).accepts d) (x : GPlan p)
    (hx : (gold p).feasible d x) (b : Bel p) : (gold p).feasible (atPrior d b) x := by
  refine ⟨hx.1,?_⟩
  intro t ht
  obtain ⟨N,_,mixes⟩ := hd.2.2.2.2.2.2 (t/8) (by positivity)
  have hc : close d N (t/8) := mixes
  obtain ⟨K0,hK⟩ := exists_nat_gt (4*(N:ℝ)/t)
  obtain ⟨σ,π,L,hs,hr,hL,g⟩ := hx.2 (t/2) (by positivity)
  refine ⟨σ,π,max L K0,hs,hr,lt_of_lt_of_le hL (le_max_left _ _),?_⟩
  intro n hn
  have hl : L ≤ n := (le_max_left _ _).trans hn
  have hk : K0 ≤ n := (le_max_right _ _).trans hn
  have large : 4*(N:ℝ)/t ≤ n := hK.le.trans (Nat.cast_le.mpr hk)
  have pos := hL.trans_le hl
  constructor
  · intro r h
    have e := perturb d hd N t ht hc σ r hs h n pos large (prior d hd) b
    change avg d σ r n - avg (atPrior d b) σ r n ≤ t/2 at e
    have old : x.uniformValue-t/2 ≤ avg d σ r n := (g n hl).1 r h
    change x.uniformValue - t ≤ avg (atPrior d b) σ r n
    linarith
  · intro s h
    have e := perturb d hd N t ht hc s π h hr n pos large b (prior d hd)
    change avg (atPrior d b) s π n - avg d s π n ≤ t/2 at e
    have old : avg d s π n ≤ x.uniformValue+t/2 := (g n hl).2 s h
    change avg (atPrior d b) s π n ≤ x.uniformValue+t
    linarith

/-- The reverse construction now needs only general finite-horizon
    facts and the stochastic path law. It does not assume the existence
    of a uniform value, even at a single prior. -/
theorem finiteTransfer (p : GParam)
    (hf : ∀ d, (gold p).accepts d → FiniteFacts d) :
    PlanGraph.Equivalent (gold p) (submitted p) := by
  apply (oldReduction p).mpr
  rintro d hd ⟨x,hx⟩
  exact family d hd (hf d hd) (fun b => ⟨x,everyPrior d hd x hx b⟩)

end Blind
open scoped ENNReal
namespace Blind
variable {p : GParam}

/-- A public history records exactly the sequence of action pairs, in order. -/
theorem recordEq (a a' : ℕ → J p) (n : ℕ) :
    hist a n = hist a' n ↔ ∀ i : Fin n, a i.val = a' i.val := by
  induction n with
  | zero => simp [hist]
  | succ n ih =>
    change hist a n ++ [a n] = hist a' n ++ [a' n] ↔ _
    rw [Fin.forall_fin_succ']
    constructor
    · intro h
      have e := congrArg List.reverse h
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at e
      exact ⟨ih.mp (List.reverse_injective e.2),e.1⟩
    · rintro ⟨q,r⟩
      exact congrArg₂ (· ++ ·) (ih.mpr q) (congrArg (fun x => [x]) r)

def drawEvent (a : ℕ → J p) (k : ℕ → K p) (m n : ℕ) (w : Ω p) : Prop :=
  label m a k w ∧ ∀ i : Fin n, (w (m+i.val)).2 = a (m+i.val)

def drawMass (s : SA p) (r : SB p) (a : ℕ → J p) (m n : ℕ) : ℝ :=
  ∏ i : Fin n, (s (hist a (m+i.val))).val (a (m+i.val)).1 *
               (r (hist a (m+i.val))).val (a (m+i.val)).2

theorem drawSeries (d : GInput p) (hd : (gold p).accepts d)
    (b : Bel p) (s : SA p) (r : SB p) (μ : Measure (Ω p))
    [IsFiniteMeasure μ] (law : Law d b s r μ) (a : ℕ → J p) (m n : ℕ)
    (k : ℕ → K p) (h : 0 < m+n) :
    E μ (fun w => if drawEvent a k m n w then (1:ℝ) else 0)
      (mass d b s r m a k * drawMass s r a m n) := by
  induction n generalizing m k with
  | zero =>
    cases m with
    | zero => omega
    | succ m => simpa [drawEvent,drawMass] using indMoment d b s r μ law m a k
  | succ n ih =>
    have all := E.sum (fun u : K p => ih (m+1) (changeAt k (m+1) u) (by omega))
    have same : changeAt a m (a m) = a := by
      funext t
      by_cases eq : t = m <;> simp [changeAt,eq]
    apply all.eq
    · intro w
      have lab (u : K p) :
          label (m+1) a (changeAt k (m+1) u) w ↔
            label m a k w ∧ (w m).2 = a m ∧ (w (m+1)).1 = u := by
        rw [← child a k m (a m) u w,same]
      rw [Finset.sum_eq_single (w (m+1)).1]
      · have ad (i : Fin n) : m + i.val.succ = m+1+i.val := by omega
        simp only [drawEvent,lab,Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,ad,
          Nat.add_zero,and_true,and_assoc]
      · intro u _ ne
        simp [drawEvent,lab,Ne.symm ne]
      · simp
    · let a0 := (s (hist a m)).val (a m).1 * (r (hist a m)).val (a m).2
      have eq (u : K p) : mass d b s r (m+1) a (changeAt k (m+1) u) =
          mass d b s r m a k * (a0 * d.transition (k m) (a m).1 (a m).2 u) := by
        have hh := childMass d b s r a k m (a m).1 (a m).2 u
        rw [Prod.mk.eta,same] at hh
        exact hh
      have fact : drawMass s r a m (n+1) = a0 * drawMass s r a (m+1) n := by
        have ad (i : Fin n) : m + i.val.succ = m+1+i.val := by omega
        unfold drawMass
        rw [Fin.prod_univ_succ]
        simp only [a0,Fin.val_zero,Nat.add_zero,Fin.val_succ,ad]
      simp only [eq,← Finset.sum_mul,← Finset.mul_sum, (hd.2.2.2.2.2.1 (k m) (a m).1 (a m).2).1.2, fact,
        mul_one,one_mul,mul_assoc]

theorem publicMarginal (d : GInput p) (hd : (gold p).accepts d)
    (b : Bel p) (s : SA p) (r : SB p) (μ : Measure (Ω p))
    [IsProbabilityMeasure μ] (law : Law d b s r μ) (n : ℕ) (a : ℕ → J p) :
    (∫ w, if hist (fun t => (w t).2) n = hist a n then (1:ℝ) else 0 ∂μ) =
      ∏ i : Fin n, (s (hist a i.val)).val (a i.val).1 * (r (hist a i.val)).val (a i.val).2 := by
  by_cases pos : 0 < n
  · have rows := E.sum (fun k : K p => drawSeries d hd b s r μ law a 0 n (fun _ => k) (by omega))
    suffices E μ (fun w => if hist (fun t => (w t).2) n = hist a n then (1:ℝ) else 0)
        (∏ i : Fin n, (s (hist a i.val)).val (a i.val).1 * (r (hist a i.val)).val (a i.val).2) from this.2
    apply rows.eq
    · intro w
      rw [Finset.sum_eq_single (w 0).1]
      · simp [drawEvent,label,recordEq]
      · intro u _ h
        simp [drawEvent,label,Ne.symm h]
      · simp
    · simp only [mass,Fin.prod_univ_zero,mul_one,← Finset.sum_mul,b.property.2,one_mul,drawMass,Nat.zero_add]
  · have e : n = 0 := by omega
    subst n
    simp [hist]

theorem publicProb (d : GInput p) (hd : (gold p).accepts d) (b : Bel p)
    (s : SA p) (r : SB p) (μ : Measure (Ω p)) [IsProbabilityMeasure μ]
    (law : Law d b s r μ) : process d b s r μ := by
  refine ⟨measure_univ,?_⟩
  intro n a
  constructor
  · intro k
    refine Eq.trans ?_ (law n a k)
    apply congrArg (fun f : Ω p → ℝ => ∫ w, f w ∂μ)
    funext w
    by_cases h : label n.val a k w <;> simp only [label] at h ⊢ <;> simp [h]
  · simpa only [div_one] using publicMarginal d hd b s r μ law n.val.pred a
end Blind


namespace Blind
namespace MatrixProof
open Set
variable {α : Type} [Fintype α]
def w (M : α → α → ℝ) (x : α → ℝ) (j : α) : ℝ := ∑ i,x i*M i j
theorem con (M : α → α → ℝ) : Continuous (w M) := by
  apply continuous_pi;intro j
  exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
theorem linear (M : α → α → ℝ) (x y : α → ℝ) (a b : ℝ) :
    w M (a • x + b • y) = a • w M x + b • w M y := by
  ext j
  simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,← mul_assoc,Finset.mul_sum]
theorem cv (M : α → α → ℝ) : Convex ℝ (w M '' stdSimplex ℝ α) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb h
  exact ⟨_,convex_stdSimplex ℝ α hx hy ha hb h,linear M x y a b⟩
theorem skew [Nonempty α] (M : α → α → ℝ) (op : ∀ i j,M i j= - M j i) :
    ∃ x ∈ stdSimplex ℝ α, ∀ j, 0≤w M x j := by
  by_contra h
  have sep : Disjoint (w M '' stdSimplex ℝ α) (Ici (0 : α → ℝ)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hw
    exact h ⟨x,hx,hw⟩
  obtain ⟨f,u,v,hf,hu,hv⟩ := geometric_hahn_banach_compact_closed (cv M)
     ((isCompact_stdSimplex _).image (con M)) (convex_Ici _) isClosed_Ici sep
  have neg : v<0 := by simpa using hv 0 (Set.mem_Ici.mpr le_rfl)
  let e := fun i : α => (Pi.single i 1 : α → ℝ)
  let a := fun i => f (e i)
  have pos (i) : 0≤a i := by
    by_contra! hi
    have he : 0≤e i := by
      intro j;change (0:ℝ)≤(Pi.single i 1 : α → ℝ) j
      simp only [Pi.single_apply];split <;> norm_num
    have m := hv ((v/a i) • e i) (smul_nonneg (div_nonneg_of_nonpos neg.le hi.le) he)
    rw [_root_.map_smul,smul_eq_mul] at m
    exact m.ne (div_mul_cancel₀ _ hi.ne).symm
  have rep (g : α → ℝ) : f g=∑ i,a i*g i := by
    have q : g=∑ i,g i • e i := by
      ext j;simp [Finset.sum_apply,e,Pi.single_apply]
    calc
      f g = f (∑ i,g i • e i) := congrArg f q
      _ = _ := by simp only [map_sum,_root_.map_smul,smul_eq_mul,a,mul_comm]
  have row (i) : (∑ j,a j * M i j)<0 := by
    have l := (hf (w M (e i)) (Set.mem_image_of_mem _ (single_mem_stdSimplex ℝ i))).trans (hu.trans neg)
    have g : w M (e i) = M i := by
      ext j;simp [w,e,Pi.single_apply]
    rw [g,rep] at l
    exact l
  have nz : ∃ i,0<a i := by
    by_contra! hh
    have q := row (Classical.choice (inferInstance : Nonempty α))
    simp [show ∀ i,a i=0 from fun i => le_antisymm (hh i) (pos i)] at q
  obtain ⟨i,hi⟩ := nz
  have g : (∑ i,a i*(∑ j,a j*M i j))<0 := by
    apply Finset.sum_neg'
    · exact fun j _ => mul_nonpos_of_nonneg_of_nonpos (pos j) (row j).le
    · exact ⟨i,Finset.mem_univ _,mul_neg_of_pos_of_neg hi (row i)⟩
  have z : (∑ i,∑ j,a i*(a j*M i j)) = -(∑ i,∑ j,a i*(a j*M i j)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro j _
    rw [← Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro i _
    rw [op i j];ring
  simp_rw [Finset.mul_sum] at g
  linarith only [z,g]
def entry {m n : ℕ} (M : Fin m → Fin n → ℝ) (a : Δ m) (b : Δ n) :=
   ∑ i, ∑ j, (a.val i * b.val j) * M i j
theorem averaging {m n : ℕ} (M : Fin m → Fin n → ℝ) (a a' : Δ m) (b b' : Δ n)
   (h : ∀ i j, (∑ l,b.val l * M i l) ≤ ∑ k,a.val k * M k j) :
   entry M a' b ≤ entry M a b' := by
  calc
    entry M a' b = ∑ i, a'.val i * ∑ l,b.val l * M i l := by
      simp only [entry,Finset.mul_sum,mul_assoc]
    _ = ∑ i, ∑ j,(a'.val i*b'.val j)*(∑ l,b.val l * M i l) := by
      apply Finset.sum_congr rfl;intro i _
      rw [← Finset.sum_mul,← Finset.mul_sum,b'.property.2,mul_one]
    _ ≤ ∑ i, ∑ j,(a'.val i*b'.val j)*(∑ k,a.val k * M k j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (a'.property.1 i).1 (b'.property.1 j).1)
    _ = ∑ j, b'.val j * ∑ k,a.val k * M k j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro j _
      rw [← Finset.sum_mul,← Finset.sum_mul,a'.property.2,one_mul]
    _ = entry M a b' := by
      unfold entry;rw [Finset.sum_comm (f:=fun i j => (a.val i * b'.val j)*M i j)]
      apply Finset.sum_congr rfl;intro j _
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
end MatrixProof
open MatrixProof in
theorem matrixGame {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (M : Fin m → Fin n → ℝ) :
    ∃ a : Δ m, ∃ b : Δ n, (∀ a' : Δ m, (∑ i, ∑ j, (a'.val i * b.val j) * M i j) ≤
      ∑ i, ∑ j, (a.val i * b.val j) * M i j) ∧ (∀ b' : Δ n,
     (∑ i, ∑ j, (a.val i * b.val j) * M i j) ≤ ∑ i, ∑ j, (a.val i * b'.val j) * M i j) := by
  letI : Nonempty (Fin m × Fin n) := ⟨⟨⟨0,hm⟩,⟨0,hn⟩⟩⟩
  let F := fun i j : Fin m × Fin n => M i.1 j.2 - M j.1 i.2
  obtain ⟨x,hx,h⟩ := skew F (by intro i j;dsimp only [F];ring)
  let f := fun i => ∑ j,x (i,j)
  let g := fun j => ∑ i,x (i,j)
  have fs : f ∈ stdSimplex ℝ (Fin m) :=
    ⟨fun i => Finset.sum_nonneg fun j _ => hx.1 _,by simpa only [Fintype.sum_prod_type] using hx.2⟩
  have gs : g ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun j => Finset.sum_nonneg fun i _ => hx.1 _,?_⟩
    dsimp only [g];rw [Finset.sum_comm];exact fs.2
  let a : Δ m := ⟨f,fun i => mem_Icc_of_mem_stdSimplex fs i,fs.2⟩
  let b : Δ n := ⟨g,fun j => mem_Icc_of_mem_stdSimplex gs j,gs.2⟩
  have qr (i j) : (∑ l,b.val l * M i l) ≤ ∑ k,a.val k * M k j := by
    have u := h (i,j)
    simp only [w,F,Fintype.sum_prod_type,mul_sub,Finset.sum_sub_distrib] at u
    simp only [a,b,g,f,Finset.sum_mul]
    rw [Finset.sum_comm (f:=fun l k => x (k,l) * M i l)]
    exact sub_nonneg.mp u
  exact ⟨a,b,fun a' => averaging M a a' b b qr,fun b' => averaging M a a b b' qr⟩
end Blind
namespace Blind.Tree
variable {p : GParam}

abbrev Profile (p : GParam) (m : ℕ) := H p → Δ m
def tail {m : ℕ} (s : Profile p m) (i : A p) (j : B p) : Profile p m :=
  fun h => s ((i,j)::h)
def join {m : ℕ} (x : Δ m) (s : A p → B p → Profile p m) : Profile p m
  | [] => x
  | (i,j)::h => s i j h
theorem lotOf {n : ℕ} (u : Δ n) : lot u.val := ⟨fun i => (u.property.1 i).1,u.property.2⟩
def pure {m : ℕ} (a : Fin m) : Δ m :=
  simplex (fun i => if i=a then 1 else 0) (by simp; intro i; split <;> norm_num)
def posterior (d : GInput p) (hd : (gold p).accepts d) (b : Bel p) (i : A p) (j : B p) : Bel p :=
  simplex (fun u => ∑ k, b.val k * d.transition k i j u) (by
    constructor
    · intro u
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (b.property.1 k).1
        ((hd.2.2.2.2.2.1 k i j).1.1 u))
    · rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,show ∀ k, ∑ u, d.transition k i j u = 1 from
        fun k => (hd.2.2.2.2.2.1 k i j).1.2,mul_one,b.property.2])
def today (d : GInput p) (b : Bel p) (i : A p) (j : B p) := ∑ k, b.val k * d.reward k i j
def pay {m n : ℕ} (x : Δ m) (y : Δ n) (M : Fin m → Fin n → ℝ) :=
  ∑ i, ∑ j, (x.val i * y.val j) * M i j
def total (d : GInput p) (hd : (gold p).accepts d) : ℕ → Bel p → SA p → SB p → ℝ
  | 0,_,_,_ => 0
  | n+1,b,s,r => pay (s []) (r []) fun i j => today d b i j +
      total d hd n (posterior d hd b i j) (tail s i j) (tail r i j)

theorem algebra (d : GInput p) (hd : (gold p).accepts d) (b : Bel p) (i : A p) (j : B p)
    (v : K p → ℝ) (c : ℝ) :
    c * (today d b i j + ∑ k, (posterior d hd b i j).val k * v k) =
    ∑ k, b.val k * (c * (d.reward k i j + ∑ u, d.transition k i j u * v u)) := by
  change c * ((∑ k, b.val k * d.reward k i j) +
    ∑ u, (∑ k, b.val k * d.transition k i j u) * v u) = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun u k =>
    b.val k * d.transition k i j u * v u)]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_assoc,← Finset.mul_sum]
  ring

theorem rotate {i j k : Type} [Fintype i] [Fintype j] [Fintype k] (f : i → j → k → ℝ) :
    (∑ a,∑ b,∑ c, f a b c) = ∑ c,∑ a,∑ b, f a b c := by
  rw [Finset.sum_comm (f:=fun c a => ∑ b, f a b c)]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_comm

theorem backEq (d : GInput p) (hd : (gold p).accepts d) (n : ℕ)
    (b : Bel p) (s : SA p) (r : SB p) (l : H p)
    (σ : p.Hist → A p → ℝ) (π : p.Hist → B p → ℝ)
    (hs : ∀ h i, (s h).val i = σ (encode d (l++h)) i)
    (hr : ∀ h j, (r h).val j = π (encode d (l++h)) j) :
    total d hd n b s r = ∑ k, b.val k * back d σ π n (encode d l) k := by
  induction n generalizing b s r l with
  | zero => simp [total,back]
  | succ n ih =>
    have e (i : A p) (j : B p) :
        total d hd n (posterior d hd b i j) (tail s i j) (tail r i j) =
        ∑ k, (posterior d hd b i j).val k * back d σ π n (d.appendPair (encode d l) i j) k := by
      rw [← step]
      apply ih
      · intro h u
        simpa only [List.append_assoc,List.singleton_append] using hs ((i,j)::h) u
      · intro h u
        simpa only [List.append_assoc,List.singleton_append] using hr ((i,j)::h) u
    rw [total,pay]
    simp only [e,hs,hr,List.append_nil,algebra d hd]
    simp only [back,Finset.mul_sum]
    exact rotate _

def lift {m : ℕ} (d : GInput p) (s : Profile p m) :=
  fun h => (s (Function.invFun (encode d) h)).val
theorem liftEq {m : ℕ} (d : GInput p) (hd : (gold p).accepts d)
    (s : Profile p m) (h : H p) (i : Fin m) :
    (s h).val i = lift d s (encode d h) i := by
  rw [lift,Function.leftInverse_invFun (uniqueHist d hd) h]
theorem turn (d : GInput p) (hd : (gold p).accepts d) (n : ℕ) (b : Bel p) (s : SA p) (r : SB p) :
    total d hd n b s r = ∑ k, b.val k * back d (lift d s) (lift d r) n d.emptyHist k :=
  backEq d hd n b s r [] (lift d s) (lift d r) (liftEq _ hd _) (liftEq _ hd _)
theorem bounded (d : GInput p) (hd : (gold p).accepts d) (n : ℕ) (b : Bel p) (s : SA p) (r : SB p) :
    0 ≤ total d hd n b s r ∧ total d hd n b s r ≤ n := by
  rw [turn]
  apply weightedBound _ _ _ _ (lotOf b)
  exact backBound d hd _ _ (fun _ => lotOf _) (fun _ => lotOf _) n _
theorem lawPay (d : GInput p) (hd : (gold p).accepts d) (n : ℕ) (b : Bel p) (s : SA p) (r : SB p)
    (μ : Measure (Ω p)) [IsFiniteMeasure μ] (h : Law d b s r μ) :
    integralPay d μ n = total d hd n b s r / n := by
  rw [turn]
  exact recursion (atPrior d b) (legalPrior d hd b) b rfl s r μ h
    (lift d s) (lift d r) (liftEq _ hd _) (liftEq _ hd _) n

theorem payMono {m n : ℕ} (x : Δ m) (y : Δ n) {M M' : Fin m → Fin n → ℝ}
    (h : ∀ i j, M i j ≤ M' i j) : pay x y M ≤ pay x y M' :=
  Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (x.property.1 i).1 (y.property.1 j).1)))
theorem minimize {m n : ℕ} (hn : 0<n) (x : Δ m) (M : Fin m → Fin n → ℝ) :
    ∃ y : Δ n, ∀ z : Δ n, pay x y M ≤ pay x z M := by
  let f := fun j => ∑ i, x.val i * M i j
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨j,_,h⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨pure j,?_⟩
  intro z
  have form (y : Δ n) : pay x y M = ∑ k, y.val k * f k := by
    rw [pay,Finset.sum_comm]
    simp only [f,Finset.mul_sum,← mul_assoc,mul_comm]
  rw [form,form]
  change (∑ k, (if k=j then 1 else 0)*f k) ≤ _
  simp only [ite_mul,zero_mul,one_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact (weightedBound z.val f (f j) (f u) (lotOf z)
    (fun i => ⟨h i (Finset.mem_univ _),hu i (Finset.mem_univ _)⟩)).1

theorem maximize {m n : ℕ} (hm : 0<m) (y : Δ n) (M : Fin m → Fin n → ℝ) :
    ∃ x : Δ m, ∀ z : Δ m, pay z y M ≤ pay x y M := by
  obtain ⟨x,hx⟩ := minimize hm y (fun i j => -M j i)
  have e (z : Δ m) : pay y z (fun i j => -M j i) = -pay z y M := by
    rw [pay,Finset.sum_comm,pay]
    simp only [mul_neg,neg_mul,Finset.sum_neg_distrib,mul_comm]
  simp only [e,neg_le_neg_iff] at hx
  exact ⟨x,hx⟩

theorem rows (d : GInput p) (hd : (gold p).accepts d) (n : ℕ) (b : Bel p) (s : SA p) :
    ∃ r, ∀ r', total d hd n b s r ≤ total d hd n b s r' := by
  induction n generalizing b s with
  | zero => exact ⟨fun _ => pure ⟨0,hd.1.2.2⟩,fun _ => le_rfl⟩
  | succ n ih =>
    choose f hf using fun i j => ih (posterior d hd b i j) (tail s i j)
    let M := fun i j => today d b i j + total d hd n (posterior d hd b i j) (tail s i j) (f i j)
    obtain ⟨z,hz⟩ := minimize hd.1.2.2 (s []) M
    refine ⟨join z f,fun r => ?_⟩
    rw [total,total]
    exact (hz (r [])).trans (payMono _ _ (fun i j => add_le_add_left (hf i j (tail r i j)) _))

theorem cols (d : GInput p) (hd : (gold p).accepts d) (n : ℕ) (b : Bel p) (r : SB p) :
    ∃ s, ∀ s', total d hd n b s' r ≤ total d hd n b s r := by
  induction n generalizing b r with
  | zero => exact ⟨fun _ => pure ⟨0,hd.1.2.1⟩,fun _ => le_rfl⟩
  | succ n ih =>
    choose f hf using fun i j => ih (posterior d hd b i j) (tail r i j)
    let M := fun i j => today d b i j + total d hd n (posterior d hd b i j) (f i j) (tail r i j)
    obtain ⟨z,hz⟩ := maximize hd.1.2.1 (r []) M
    refine ⟨join z f,fun s => ?_⟩
    rw [total,total]
    exact (payMono _ _ (fun i j => add_le_add_left (hf i j (tail s i j)) _)).trans (hz (s []))

def MatrixTheorem := ∀ {m n : ℕ}, 0 < m → 0 < n → ∀ M : Fin m → Fin n → ℝ,
    ∃ x : Δ m, ∃ y : Δ n, (∀ v, pay v y M ≤ pay x y M) ∧ (∀ w, pay x y M ≤ pay x w M)
theorem saddle (mat : MatrixTheorem) (d : GInput p) (hd : (gold p).accepts d)
    (n : ℕ) (b : Bel p) :
    ∃ s r, (∀ s', total d hd n b s' r ≤ total d hd n b s r) ∧
      (∀ r', total d hd n b s r ≤ total d hd n b s r') := by
  induction n generalizing b with
  | zero => exact ⟨fun _ => pure ⟨0,hd.1.2.1⟩,fun _ => pure ⟨0,hd.1.2.2⟩,fun _ => le_rfl,fun _ => le_rfl⟩
  | succ n ih =>
    choose f g hf hg using fun i j => ih (posterior d hd b i j)
    let M := fun i j => today d b i j + total d hd n (posterior d hd b i j) (f i j) (g i j)
    obtain ⟨x,y,hx,hy⟩ := mat hd.1.2.1 hd.1.2.2 M
    refine ⟨join x f,join y g,fun s => ?_,fun r => ?_⟩
    · rw [total,total]
      apply le_trans _ (hx (s []))
      exact payMono _ _ (fun i j => add_le_add_left (hf i j (tail s i j)) _)
    · rw [total,total]
      apply le_trans (hy (r []))
      exact payMono _ _ (fun i j => add_le_add_left (hg i j (tail r i j)) _)

theorem finite (mat : MatrixTheorem) (d : GInput p) (hd : (gold p).accepts d) (n : Horizon) (b : Bel p) :
    Saddle (fun s r => total d hd n.val b s r / n.val) := by
  have pos : 0 < (n.val:ℝ) := by exact_mod_cast n.property
  constructor
  · intro s
    obtain ⟨r,h⟩ := rows d hd n.val b s
    exact ⟨r,fun y => div_le_div_of_nonneg_right (h y) pos.le⟩
  · intro r
    obtain ⟨s,h⟩ := cols d hd n.val b r
    exact ⟨s,fun y => div_le_div_of_nonneg_right (h y) pos.le⟩
  · obtain ⟨s,r,hs,hr⟩ := saddle mat d hd n.val b
    have h := bounded d hd n.val b s r
    exact ⟨s,r,⟨div_nonneg h.1 pos.le, (div_le_one pos).mpr h.2⟩,
        fun y => div_le_div_of_nonneg_right (hr y) pos.le,fun y => div_le_div_of_nonneg_right (hs y) pos.le⟩
end Blind.Tree
namespace Blind.Cylinder
open Set
variable {X Y : Type}
def discrete (f : ℝ → X) := ∀ g : X → ℝ → Prop, (∀ x, MeasurableSet {t | g x t}) →
  MeasurableSet {t | g (f t) t}
theorem compose {f : ℝ → X} (hf : discrete f) {g : X → ℝ → Y} (hg : ∀ x, discrete (g x)) :
    discrete (fun t => g (f t) t) :=
  fun u hu => hf (fun x t => u (g x t) t) (fun x => hg x _ hu)
theorem pureMap {f : ℝ → X} (hf : discrete f) (g : X → Y) : discrete (fun t => g (f t)) :=
  fun u hu => hf (fun x => u (g x)) (fun x => hu _)
theorem valid [MeasurableSpace X] {f : ℝ → X} (hf : discrete f) : Measurable f := by
  intro S _
  apply hf (fun x _ => x ∈ S)
  intro x
  by_cases hx : x ∈ S <;> simp [hx]

structure Split (X : Type) (l : ℝ) (m : X → ℝ) (s : Finset X) where
  pick : ℝ → X
  start : X → ℝ
  meas : discrete pick
  inside : ∀ x ∈ s, ∀ t, (t ∈ Ico l (l+∑ y ∈ s, m y) ∧ pick t = x) ↔
    t ∈ Ico (start x) (start x + m x)
  inSet : ∀ t ∈ Ico l (l+∑ y ∈ s, m y), pick t ∈ s

theorem existsSplit [Nonempty X] (l : ℝ) (m : X → ℝ) (hm : ∀ x, 0 ≤ m x)
    (s : Finset X) : Nonempty (Split X l m s) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨⟨fun _ => Classical.arbitrary X,fun _ => l,?_,?_,?_⟩⟩
    · exact fun g h => h _
    · simp
    · simp
  | @insert x s hx ih =>
    obtain ⟨b⟩ := ih
    let h := l + ∑ y ∈ s, m y
    let pick := fun t => if h ≤ t then x else b.pick t
    let start := fun y => if y=x then h else b.start y
    have stop : l + ∑ y ∈ insert x s, m y = h + m x := by
      rw [Finset.sum_insert hx];dsimp only [h];ring
    have lb : l ≤ h := le_add_of_nonneg_right (Finset.sum_nonneg (fun y _ => hm y))
    have ub : h ≤ h + m x := le_add_of_nonneg_right (hm x)
    refine ⟨⟨pick,start,?_,?_,?_⟩⟩
    · intro g hg
      have e : {t | g (pick t) t} =
          (Ici h ∩ {t | g x t}) ∪ (Iio h ∩ {t | g (b.pick t) t}) := by
        ext t
        by_cases ht : h ≤ t
        · simp [pick,ht,not_lt.mpr ht]
        · simp [pick,ht,not_le.mp ht]
      rw [e]
      exact (measurableSet_Ici.inter (hg _)).union (measurableSet_Iio.inter (b.meas g hg))
    · intro y hy t
      rw [stop]
      by_cases z : y=x
      · subst y
        simp only [start,if_true]
        by_cases ht : h ≤ t
        · simp [pick,ht,lb.trans ht]
        · have e : l ≤ t → b.pick t ≠ x := by
            intro lo eq
            have mem := b.inSet t ⟨lo,not_le.mp ht⟩
            exact hx (eq ▸ mem)
          simp only [pick,if_neg ht,mem_Ico]
          exact ⟨fun v => (e v.1.1 v.2).elim,fun v => (ht v.1).elim⟩
      · have hs := (Finset.mem_insert.mp hy).resolve_left z
        rw [show start y = b.start y from if_neg z,← b.inside y hs t]
        change (_ ∧ pick t = y) ↔ t ∈ Ico l h ∧ b.pick t = y
        by_cases ht : h ≤ t
        · simp [pick,ht,not_lt.mpr ht,Ne.symm z]
        · have lo := not_le.mp ht
          simp [pick,ht,lo,lo.trans_le ub]
    · intro t ht
      rw [stop] at ht
      by_cases lo : h ≤ t
      · simp [pick,lo]
      · have mem := b.inSet t ⟨ht.1,not_le.mp lo⟩
        simp [pick,lo,mem]

def splitAll [Fintype X] [Nonempty X] (l : ℝ) (m : X → ℝ) (hm : ∀ x, 0 ≤ m x) :=
  Classical.choice (existsSplit l m hm Finset.univ)
end Blind.Cylinder
namespace Blind.Cylinder
open Set
variable {p : GParam}
structure Node (p : GParam) where
   current : K p
   record : H p
   lo : ℝ
   width : ℝ
   hp : 0 ≤ width
abbrev Symbol (p : GParam) := J p × K p
def size (d : GInput p) (s : SA p) (r : SB p) (v : Node p) (c : Symbol p) :=
  v.width * ((s v.record).val c.1.1 * (r v.record).val c.1.2 *
    d.transition v.current c.1.1 c.1.2 c.2)
theorem positive (d : GInput p) (hd : (gold p).accepts d) (s : SA p) (r : SB p)
    (v : Node p) (c : Symbol p) : 0 ≤ size d s r v c :=
  mul_nonneg v.hp (mul_nonneg (mul_nonneg ((s _).property.1 _).1 ((r _).property.1 _).1)
    ((hd.2.2.2.2.2.1 _ _ _).1.1 _))
theorem sumWidth (d : GInput p) (hd : (gold p).accepts d) (s : SA p) (r : SB p)
    (v : Node p) : (∑ c, size d s r v c) = v.width := by
  simp only [size,Fintype.sum_prod_type,← Finset.mul_sum,
    show ∀ i j, ∑ u, d.transition v.current i j u = 1 from
      fun i j => (hd.2.2.2.2.2.1 _ i j).1.2,mul_one,(s _).property.2,(r _).property.2]
variable [Nonempty (K p)] [Nonempty (J p)]
def roots (b : Bel p) := splitAll 0 b.val (fun k => (b.property.1 k).1)
def branches (d : GInput p) (hd : (gold p).accepts d) (s : SA p) (r : SB p) (v : Node p) :=
   splitAll v.lo (size d s r v) (positive d hd s r v)
def nextNode (d : GInput p) (hd : (gold p).accepts d) (s : SA p) (r : SB p) (v : Node p)
    (c : Symbol p) : Node p :=
  ⟨c.2,v.record++[c.1],(branches d hd s r v).start c,size d s r v c,positive d hd s r v c⟩

def node (d : GInput p) (hd : (gold p).accepts d) (b : Bel p) (s : SA p) (r : SB p) : ℕ → ℝ → Node p
   | 0,t =>
      let k := (roots b).pick t
      ⟨k,[],(roots b).start k,b.val k,(b.property.1 k).1⟩
   | n+1,t =>
      let v := node d hd b s r n t
      nextNode d hd s r v ((branches d hd s r v).pick t)

def frame (d : GInput p) (hd : (gold p).accepts d) (b : Bel p) (s : SA p) (r : SB p) (t : ℝ) : Ω p :=
  fun n => let v := node d hd b s r n t
           (v.current, ((branches d hd s r v).pick t).1)
theorem simple (d : GInput p) (hd : (gold p).accepts d) (b : Bel p) (s : SA p) (r : SB p) (n : ℕ) :
    discrete (node d hd b s r n) := by
  induction n with
  | zero =>
    exact pureMap (Y:=Node p) (roots b).meas fun k => ⟨k,[],(roots b).start k,b.val k,(b.property.1 k).1⟩
  | succ n ih =>
    exact compose ih (g:=fun v t => nextNode d hd s r v ((branches d hd s r v).pick t))
      (fun v => pureMap (branches d hd s r v).meas _)
theorem measurable (d : GInput p) (hd : (gold p).accepts d) (b : Bel p) (s : SA p) (r : SB p) :
    Measurable (frame d hd b s r) := by
  apply measurable_pi_lambda
  intro n
  apply valid
  exact compose (simple d hd b s r n)
     (g:=fun v t => (v.current,((branches d hd s r v).pick t).1))
     (fun v => pureMap (branches d hd s r v).meas (fun y => (v.current,y.1)))

theorem labelStep (a : ℕ → J p) (k : ℕ → K p) (n : ℕ) (w : Ω p) :
    label (n+1) a k w ↔ label n a k w ∧ ((w n).2,(w (n+1)).1) = (a n,k (n+1)) := by
  have h := child a k n (a n) (k (n+1)) w
  have id {α : Type} (f : ℕ → α) (u : ℕ) : changeAt f u (f u) = f := by
    funext i
    by_cases hi : i=u <;> simp [changeAt,hi]
  simpa only [id,Prod.mk.injEq] using h

theorem massStep (d : GInput p) (b : Bel p) (s : SA p) (r : SB p)
    (a : ℕ → J p) (k : ℕ → K p) (n : ℕ) :
    mass d b s r (n+1) a k = mass d b s r n a k *
      ((s (hist a n)).val (a n).1 * (r (hist a n)).val (a n).2 *
       d.transition (k n) (a n).1 (a n).2 (k (n+1))) := by
  simp only [mass,Fin.prod_univ_castSucc,← mul_assoc]
  rfl

theorem cylinder (d : GInput p) (hd : (gold p).accepts d) (b : Bel p) (s : SA p) (r : SB p)
    (a : ℕ → J p) (k : ℕ → K p) (n : ℕ) :
    ∃ v : Node p, v.current = k n ∧ v.record = hist a n ∧ v.width = mass d b s r n a k ∧
      (∀ t, (t ∈ Ico 0 1 ∧ label n a k (frame d hd b s r t)) ↔ t ∈ Ico v.lo (v.lo+v.width)) ∧
      ∀ t, t ∈ Ico 0 1 → label n a k (frame d hd b s r t) → node d hd b s r n t = v := by
  induction n with
  | zero =>
    refine ⟨⟨k 0,[],(roots b).start (k 0), b.val (k 0),(b.property.1 _).1⟩,rfl,rfl,?_,?_,?_⟩
    · simp [mass]
    · intro t
      have u := (roots b).inside (k 0) (Finset.mem_univ _) t
      rw [b.property.2,zero_add] at u
      simpa [label,frame,node] using u
    · intro t _ h
      have h' : (roots b).pick t = k 0 := h.1
      simp only [node,h']
  | succ n ih =>
    obtain ⟨v,vc,vr,vw,inside,chosen⟩ := ih
    let key : Symbol p := (a n,k (n+1))
    let part := branches d hd s r v
    have pair (t : ℝ) (u : t ∈ Ico 0 1) (g : label n a k (frame d hd b s r t)) :
        ((frame d hd b s r t n).2,(frame d hd b s r t (n+1)).1) = part.pick t := by
      change (((branches d hd s r (node d hd b s r n t)).pick t).1,
        ((branches d hd s r (node d hd b s r n t)).pick t).2) = _
      rw [chosen t u g]
    refine ⟨nextNode d hd s r v key,rfl,?_,?_,?_,?_⟩
    · change v.record ++ [a n] = hist a n ++ [a n]
      rw [vr]
    · change size d s r v key = _
      rw [massStep,size,vr,vc,vw]
    · intro t
      have rel := part.inside key (Finset.mem_univ _) t
      rw [sumWidth d hd s r v,← inside] at rel
      rw [labelStep,← and_assoc]
      apply Iff.trans _ rel
      apply and_congr_right
      intro h
      rw [pair t h.1 h.2]
    · intro t ht he
      obtain ⟨g,y⟩ := (labelStep _ _ _ _).mp he
      rw [pair t ht g] at y
      rw [node]
      dsimp only
      rw [chosen t ht g]
      exact congrArg (nextNode d hd s r v) y

def drawn (d : GInput p) (hd : (gold p).accepts d) (b : Bel p) (s : SA p) (r : SB p) :=
  (volume.restrict (Ico (0:ℝ) 1)).map (frame d hd b s r)
theorem probability (d : GInput p) (hd : (gold p).accepts d) (b : Bel p) (s : SA p) (r : SB p) :
    IsProbabilityMeasure (drawn d hd b s r) := by
  constructor
  rw [drawn,Measure.map_apply (measurable d hd b s r) MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ico]
  norm_num

theorem distribution (d : GInput p) (hd : (gold p).accepts d) (b : Bel p) (s : SA p) (r : SB p) :
    Law d b s r (drawn d hd b s r) := by
  intro n a k
  let F := frame d hd b s r
  let E := {w | label n.val a k w}
  have hm : MeasurableSet E := measurableLabel n.val a k
  obtain ⟨v,_,_,width,inside,_⟩ := cylinder d hd b s r a k n.val
  have eq : (F ⁻¹' E ∩ Ico 0 1) = Ico v.lo (v.lo+v.width) := by
    ext t
    rw [← inside t]
    exact and_comm
  have obs : (fun w => if label n.val a k w then (1:ℝ) else 0) =
      E.indicator (fun _ => (1:ℝ)) := by
    funext w
    simp only [E,Set.indicator,Set.mem_setOf_eq]
  rw [obs,integral_indicator_const _ hm,drawn,
      Measure.map_apply (measurable d hd b s r) hm,
      Measure.restrict_apply ((measurable d hd b s r) hm),eq,
      Real.volume_Ico,add_sub_cancel_left,ENNReal.toReal_ofReal v.hp,smul_eq_mul,mul_one,width]
end Blind.Cylinder

theorem assembled (p : GParam) (d : GInput p) (hd : (gold p).accepts d) : FiniteFacts d := by
  intro b
  letI : Nonempty (K p) := ⟨⟨0,hd.1.1⟩⟩
  letI : Nonempty (J p) := ⟨⟨⟨0,hd.1.2.1⟩,⟨0,hd.1.2.2⟩⟩⟩
  let μ := Cylinder.drawn d hd b
  have prob (s : SA p) (r : SB p) : IsProbabilityMeasure (μ s r) := Cylinder.probability d hd b s r
  have law (s : SA p) (r : SB p) : Law d b s r (μ s r) := Cylinder.distribution d hd b s r
  refine ⟨μ,?_,?_⟩
  · intro s r
    letI := prob s r
    exact publicProb d hd b s r _ (law s r)
  · intro n
    have e : (fun s r => integralPay d (μ s r) n.val) =
        (fun s r => Tree.total d hd n.val b s r / n.val) := by
      funext s r
      letI := prob s r
      exact Tree.lawPay d hd n.val b s r _ (law s r)
    rw [e]
    apply Tree.finite _ d hd n b
    intro m k hm hk M
    exact matrixGame hm hk M


/-- Strict decisions (including equality on the negative side) and the
    two-sided approximation relation depend only on the common uniform value.
    This does not assert any executable exact threshold algorithm. -/
def admissibleDecision (v threshold tolerance : ℝ) (answer : Bool) :=
  (threshold+tolerance < v → answer = true) ∧
  (v < threshold-tolerance → answer = false)
theorem comparisons {p : GParam} (d : GInput p) (hd : (gold p).accepts d)
    (x : GPlan p) (hx : (gold p).feasible d x) (y : (submitted p).Raw d)
    (hy : (submitted p).feasible d y) (threshold tolerance : ℝ) :
    (((gold p).value d x > threshold) ↔ ((submitted p).value d y > threshold)) ∧
    (∀ answer, admissibleDecision ((gold p).value d x) threshold tolerance answer ↔
       admissibleDecision ((submitted p).value d y) threshold tolerance answer) := by
  have e : (submitted p).value d y = (gold p).value d x :=
    (observed d hd y).2.trans (congrArg WholeReference.Plan.uniformValue
      (Blind.unique d _ x (sound d hd y hy) hx))
  rw [e]
  exact ⟨Iff.rfl,fun _ => Iff.rfl⟩
theorem effective (p : GParam) : PlanGraph.Equivalent (gold p) (submitted p) :=
  finiteTransfer p (assembled p)
end

#print axioms Blind.rangeBound
#print axioms Blind.perturb
#print axioms Blind.everyPrior
#print axioms Blind.finiteTransfer
#print axioms Blind.finiteRows
#print axioms Blind.family
#print axioms Blind.underTheorems
#print axioms Blind.filteredStep
#print axioms Blind.recursion
#print axioms Blind.uniqueHist
#print axioms Blind.observed
#print axioms Blind.sound
#print axioms Blind.unique
#print axioms oldReduction
#print axioms Blind.Tree.lawPay
#print axioms Blind.Tree.minimize
#print axioms Blind.Tree.finite
#print axioms Blind.Cylinder.existsSplit
#print axioms Blind.Cylinder.cylinder
#print axioms Blind.Cylinder.probability
#print axioms Blind.Cylinder.distribution
#print axioms Blind.matrixGame
#print axioms Blind.publicProb
#print axioms Blind.Tree.saddle
#print axioms Blind.Tree.bounded
#print axioms assembled
#print axioms comparisons
#print axioms effective

theorem R13exact : ∀ p : GParam, PlanGraph.Equivalent (WholeReference.model p) (submitted p) := effective
#print axioms R13exact
#check R13exact
#check Blind.rangeBound
#check Blind.perturb
#check Blind.everyPrior
#check Blind.finiteTransfer
#check Blind.finiteRows
#check Blind.family
#check Blind.underTheorems
#check Blind.filteredStep
#check Blind.recursion
#check Blind.uniqueHist
#check Blind.observed
#check Blind.sound
#check Blind.unique
#check oldReduction
#check Blind.Tree.lawPay
#check Blind.Tree.minimize
#check Blind.Tree.finite
#check Blind.Cylinder.existsSplit
#check Blind.Cylinder.cylinder
#check Blind.Cylinder.probability
#check Blind.Cylinder.distribution
#check Blind.matrixGame
#check Blind.publicProb
#check Blind.Tree.saddle
#check Blind.Tree.bounded
#check assembled
#check comparisons
#check effective
