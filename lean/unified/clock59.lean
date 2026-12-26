import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxRecDepth 8000

namespace Clock59
noncomputable section
open WholeReference Classical MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable
abbrev par : GParam := ⟨1⟩
def d : GInput par := ⟨fun _ => 2,fun _ => 1,fun _ _ => 1⟩
theorem admitted : (model par).accepts d :=
  ⟨by decide,fun _ => ⟨by norm_num [d],zero_lt_one⟩,fun _ _ => rfl⟩
abbrev Hist (n : Nat) := Fin n → ℝ × ((I par × Bool) × (Count par × Action par))
abbrev Record (n : Nat) := Hist n × (ℝ × ((I par × Bool) × Count par))
def running {n : Nat} (h : Record n) := 0 < h.2.1 ∧ ∀ j, 0 < (h.1 j).1
def pair : Action par := fun _ _ => 1
def choose {n : Nat} (h : Record n) := (∃ j, h.2.1 < (h.1 j).1) ∧ 2 ≤ h.2.2.2 0
def policy (n : Nat) (h : Record n) (a : Action par) : ℝ :=
  if running h then if a = (if choose h then pair else 0) then 1 else 0 else 0

theorem measurable {n : Nat} (E : (Record n → Prop) → Prop)
    (full : E (fun _ => True))
    (compl : ∀ S, E S → E (fun h => ¬S h))
    (countable : ∀ S : Nat → Record n → Prop, (∀ k, E (S k)) → E (fun h => ∃ k, S k h))
    (now : ∀ u, E (fun h => h.2.1 < u))
    (tag : ∀ x, E (fun h => h.2.2 = x))
    (before : ∀ j u, E (fun h => (h.1 j).1 < u))
    (a : Action par) (u : ℝ) : E (fun h => policy n h a < u) := by
  letI M : MeasurableSpace (Record n) := {
    MeasurableSet' := E
    measurableSet_empty := by
      convert compl _ full using 1
      funext h
      simp
      exact Set.not_mem_empty h
    measurableSet_compl := compl
    measurableSet_iUnion := by
      intro S hS
      convert countable S hS using 1
      funext h
      exact propext Set.mem_iUnion
  }
  have cur : Measurable (fun h : Record n => h.2.1) := measurable_of_Iio now
  have old (j : Fin n) : Measurable (fun h : Record n => (h.1 j).1) := measurable_of_Iio (before j)
  have ok : MeasurableSet {h : Record n | running h} := by
    simp only [running,Set.setOf_and,Set.setOf_forall]
    exact (measurableSet_lt measurable_const cur).inter (MeasurableSet.iInter fun j =>
      measurableSet_lt measurable_const (old j))
  have info : Measurable (fun h : Record n => h.2.2) := measurable_to_countable (fun y => tag y.2.2)
  have yes : MeasurableSet {h : Record n | choose h} := by
    simp only [choose,Set.setOf_and,Set.setOf_exists]
    exact (MeasurableSet.iUnion fun j => measurableSet_lt cur (old j)).inter
      (measurableSet_le measurable_const ((measurable_pi_apply 0).comp info.snd))
  have m : Measurable (fun h : Record n => policy n h a) := by
    unfold policy
    apply Measurable.ite ok _ measurable_const
    have eq : (fun h : Record n => if a = (if choose h then pair else 0) then (1:ℝ) else 0) =
        (fun h => if choose h then (if a=pair then (1:ℝ) else 0) else (if a=0 then 1 else 0)) := by
      funext h; by_cases hy : choose h <;> simp only [hy,if_true,if_false]
    rw [eq]
    exact Measurable.ite yes measurable_const measurable_const
  exact m (measurableSet_Iio (a:=u))

theorem offered : (submitted par).feasible d policy := by
  constructor
  · intro n h
    constructor
    · intro b
      constructor
      · unfold policy; split_ifs <;> norm_num
      · intro invalid
        unfold policy
        split
        · next hr =>
          by_cases hb : b = (if choose h then pair else 0)
          ·
            subst b
            exfalso
            apply invalid
            refine ⟨⟨hr.1,fun j => ⟨hr.2 j,?_⟩⟩,?_,?_⟩
            · intro i k hlt
              exact (ne_of_lt hlt (Subsingleton.elim _ _)).elim
            · intro i k hlt
              exact (ne_of_lt hlt (Subsingleton.elim _ _)).elim
            · intro i
              rw [Subsingleton.elim i 0]
              by_cases hy : choose h
              · simpa [hy,pair,par,I,Fin.sum_univ_one] using hy.2
              · simp [hy]
          · rw [if_neg hb]
        · rfl
    · intro hgood
      have r : running h := ⟨hgood.1,fun j => (hgood.2 j).1⟩
      simp [policy,r,tsum_ite_eq]
  · intro n E h b u
    exact measurable E h.1.1 h.1.2.1 h.1.2.2 h.2.1 h.2.2.1 (fun j => (h.2.2.2 j).1) b u

def first (s : ℝ) : Fin 1 → Step par := fun _ => ((s,(0,true)),0)
def second (s t : ℝ) : Record 1 :=
  (fun _ => (s,(0,true),(fun _ => 1),0),t,(0,true),(fun _ => 2))

theorem publicReads (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : t < s) :
    ((submitted par).observe d policy).probability 1 (first s) (t,(0,true)) pair = 1 := by
  dsimp only [submitted]
  norm_num [policy,running,choose,first,par,I,Fin.sum_univ_one,Fin.forall_fin_one,
    Fin.exists_fin_one,hs,ht,hst]

theorem scoredReads (s t : ℝ) (ht : 0 < t) : policy 1 (second s (s+t)) pair = 0 := by
  have ne : pair ≠ 0 := by intro e;have := congrFun (congrFun e 0) 0; norm_num [pair] at this
  have no : ¬ choose (second s (s+t)) := by
    rintro ⟨⟨j,h⟩,_⟩
    change s+t < s at h
    linarith
  simp [policy,no,ne]
end
end Clock59

namespace Clock59
noncomputable section
open WholeReference Classical MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxRecDepth 8000

abbrev Layer := (n : ℕ) → Hist n → ℝ → Count par → ℝ
def extend {n : ℕ} (h : Hist n) (t : ℝ) (tag : I par × Bool) (v : Count par)
    (a : Action par) : Hist (n+1) :=
  fun j => if hj : j.val < n then h ⟨j.val,hj⟩ else (t,tag,v,a)
def next (v : Count par) (i : I par) (b : Bool) : Count par :=
  fun j => if j = i then (if b = true then v j+1 else v j-1) else v j
def net (v : Count par) (a : Action par) : Count par :=
  fun i => v i - ∑ j, (a i j + a j i)
def valid (v : Count par) (a : Action par) :=
  (∀ i j, j < i → a i j = 0) ∧ ∀ i, ∑ j, (a i j + a j i) ≤ v i
def earn (a : Action par) := ∑ i, ∑ j, d.reward i j * (a i j : ℝ)
def term (r : Layer) {n : ℕ} (h : Hist n) (t : ℝ) (tag : I par × Bool) (v : Count par)
    (a : Action par) : ℝ :=
  if ((∀ i j, j < i → a i j = 0) ∧ ∀ i, ∑ j, (a i j + a j i) ≤ v i)
    then policy n (h,t,tag,v) a *
    (earn a + r (Nat.succ n) (extend h t tag v a) t (net v a))
  else 0
def kernel (T : ℝ) (_ : ℕ) (r : Layer) : Layer :=
  fun n h t v =>
    ∫ u : ℝ, if u > 0 ∧ t+u ≤ T then
      Real.exp (-((∑ i, (d.arrival i+d.departure i*(v i : ℝ))) * u)) *
        (∑ i, ∑ b : Bool, if b=true ∨ v i > 0 then
          (if b=true then d.arrival i else d.departure i*(v i : ℝ)) *
            ∑' a, term r h (t+u) (i,b) (next v i b) a
          else 0)
      else 0

def depth (T : ℝ) : ℕ → Layer :=
  Nat.rec (motive := fun _ => Layer) (fun _ _ _ _ => 0) (kernel T)

def price : ℝ :=
  sSup (Set.range fun a : ℝ =>
    sInf (Set.range fun b : ℝ =>
      let T := max (Real.exp a) b
      (sSup (Set.range fun k : ℕ =>
        sInf (Set.range fun l : ℕ =>
          sSup (Set.range fun h : Hist 0 =>
            depth T (max k l) 0 h 0 (fun _ => 0))))) / T))

set_option maxHeartbeats 180000 in
theorem formula : (submitted par).value d policy = price := rfl

def sorted {n : ℕ} (h : Hist n) (t : ℝ) := ∀ j, (h j).1 ≤ t
theorem zeroTerm {n : ℕ} (h : Hist n) (t : ℝ) (tag : I par × Bool) (v : Count par)
    (a : Action par) (hh : sorted h t) (r : Layer)
    (hr : ∀ m h s z, sorted h s → r m h s z = 0) :
    term r h t tag v a = 0 := by
  have h' : sorted (extend h t tag v a) t := by
    intro j
    dsimp only [extend]
    split
    · exact hh _
    · exact le_rfl
  have no : ¬ choose (h,t,tag,v) := by
    rintro ⟨⟨j,hj⟩,_⟩
    exact (not_lt.mpr (hh j)) hj
  unfold term
  rw [hr _ _ _ _ h']
  by_cases ha : a = 0
  · subst a
    simp [earn]
  · simp [policy,no,ha]

theorem zeroDepth (T : ℝ) (k : ℕ) :
    ∀ n h t v, sorted h t → depth T k n h t v = 0 := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro n h t v hh
    change kernel T k (depth T k) n h t v = 0
    unfold kernel
    apply integral_eq_zero_of_ae
    apply Filter.eventually_of_forall
    intro u
    dsimp only [Pi.zero_apply]
    split
    · rename_i hu
      have hh' : sorted h (t+u) := fun j => (hh j).trans (le_add_of_nonneg_right hu.1.le)
      have ez (tag : I par × Bool) (v : Count par) (a : Action par) :
          term (depth T k) h (t+u) tag v a = 0 := zeroTerm _ _ _ _ _ hh' _ ih
      simp [ez]
    · rfl

theorem scoreZero : (submitted par).value d policy = 0 := by
  rw [formula]
  have e (T : ℝ) (k : ℕ) (h : Hist 0) :
      depth T k 0 h 0 (fun _ => 0) = 0 :=
    zeroDepth T k 0 h 0 _ (fun j => Fin.elim0 j)
  simp [price,e,Set.range_const]

end
end Clock59

namespace Clock59
noncomputable section
open WholeReference Classical MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxRecDepth 8000

def hist (n : ℕ) (ω : Path par) : Fin n → Step par := fun i => ω i.val
def obs (n : ℕ) (ω : Path par) := (hist n ω,(ω n).1)
def arrivals (s : ℝ) (e : Event par) := s < e.1 ∧ e.2 = (0,true)
def initial : Set ((Fin 0 → Step par) × Event par) := {z | arrivals 2 z.2}
def seen : Set (Fin 1 → Step par) := {h | arrivals 2 (h 0).1 ∧ (h 0).2 = 0}
def joint : Set ((Fin 1 → Step par) × Event par) :=
  {z | z.1 ∈ seen ∧ arrivals (1/2) z.2 ∧ z.2.1 ≤ 1}
def mass (v : Count par) := ∑ i, (d.arrival i + d.departure i * (v i : ℝ))
def hazard (v : Count par) (z : ℝ) := Real.exp (-(mass v)*z) * d.arrival 0 / mass v
def stock (ω : Path par) (i : I par) :=
  (if (ω 0).1.2.1 = i then (if (ω 0).1.2.2 then (0:ℕ)+1 else 0-1) else 0) -
  (2*(ω 0).2 i i + (∑ j : I par, if j<i then (ω 0).2 j i else 0) +
   ∑ j : I par, if i<j then (ω 0).2 i j else 0)

theorem arrM (s : ℝ) : MeasurableSet {e : Event par | arrivals s e} :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurable_snd (measurableSet_singleton (0,true)))

theorem seenM : MeasurableSet seen :=
  (((measurable_pi_apply 0).fst) (arrM 2)).inter
    (((measurable_pi_apply 0).snd) (measurableSet_singleton 0))

theorem jointM : MeasurableSet joint :=
  (measurable_fst seenM).inter
    ((measurable_snd (arrM _)).inter (measurableSet_le measurable_snd.fst measurable_const))

theorem histM (n : ℕ) : Measurable (hist n) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply i.val

theorem obsM (n : ℕ) : Measurable (obs n) :=
  (histM n).prod_mk ((measurable_pi_apply n).fst)

theorem lawFirst (r : Run par) (hr : (model par).feasible d r) :
    0 < (r.law {ω | obs 0 ω ∈ initial}).toReal := by
  letI : IsProbabilityMeasure r.law := hr.1
  have h := hr.2.2.2.2.1 0 Set.univ MeasurableSet.univ 2 (by norm_num) (0,true)
  change (r.law {ω | hist 0 ω ∈ Set.univ ∧ arrivals 2 (ω 0).1}).toReal =
    ∫ _ in {ω : Path par | hist 0 ω ∈ Set.univ}, hazard (fun _ => 0) 2 ∂r.law at h
  simp only [Set.mem_univ,true_and,Set.setOf_true] at h
  change 0 < (r.law {ω | arrivals 2 (ω 0).1}).toReal
  rw [h,integral_const,Measure.restrict_apply_univ]
  simp [smul_eq_mul]
  unfold hazard
  have e : mass (fun _ => 0) = 2 := by norm_num [mass,par,d,I,Fin.sum_univ_one]
  rw [e]
  exact div_pos (mul_pos (Real.exp_pos _) (by norm_num [d])) (by norm_num)

theorem lawNext (r : Run par) (hr : (model par).feasible d r) (z : ℝ) (hz : 0 ≤ z) :
    (r.law {ω | hist 1 ω ∈ seen ∧ arrivals z (ω 1).1}).toReal =
    (r.law {ω | hist 1 ω ∈ seen}).toReal * (Real.exp (-3*z) * 2 / 3) := by
  have h := hr.2.2.2.2.1 1 seen seenM z hz (0,true)
  change (r.law {ω | hist 1 ω ∈ seen ∧ arrivals z (ω 1).1}).toReal =
    ∫ ω in {ω : Path par | hist 1 ω ∈ seen}, hazard (stock ω) z ∂r.law at h
  have hh : (∫ ω in {ω : Path par | hist 1 ω ∈ seen}, hazard (stock ω) z ∂r.law) =
      ∫ _ in {ω : Path par | hist 1 ω ∈ seen}, Real.exp (-3*z) * 2 / 3 ∂r.law := by
    apply integral_congr_ae
    apply Filter.Eventually.mono (ae_restrict_mem ((histM 1) seenM))
    intro ω hw
    have ht : (ω 0).1.2 = (0,true) := hw.1.2
    have ha : (ω 0).2 = 0 := hw.2
    have e : mass (stock ω) = 3 := by
      norm_num [mass,stock,ht,ha,par,d,I,Fin.sum_univ_one]
    dsimp only [hazard]
    rw [e]
    rfl
  rw [h,hh,integral_const,Measure.restrict_apply_univ]
  rfl

theorem lawAct (r : Run par) (hr : (model par).feasible d r) (n : ℕ)
    (H : Set ((Fin n → Step par) × Event par)) (hm : MeasurableSet H)
    (a : Action par) (ha : ∀ ω, obs n ω ∈ H →
    r.policy.probability n (hist n ω) (ω n).1 a = 1)
    (hpos : 0 < (r.law {ω | obs n ω ∈ H}).toReal) :
    0 < (r.law {ω | obs n ω ∈ H ∧ (ω n).2 = a}).toReal := by
  have h := hr.2.2.2.2.2 n H hm a
  change (r.law {ω | obs n ω ∈ H ∧ (ω n).2 = a}).toReal =
    ∫ ω in {ω | obs n ω ∈ H}, r.policy.probability n (hist n ω) (ω n).1 a ∂r.law at h
  have hh : (∫ ω in {ω | obs n ω ∈ H}, r.policy.probability n (hist n ω) (ω n).1 a ∂r.law) =
      ∫ _ in {ω | obs n ω ∈ H}, (1 : ℝ) ∂r.law := by
    apply integral_congr_ae
    apply Filter.Eventually.mono (ae_restrict_mem ((obsM n) hm))
    exact ha
  rw [h,hh,integral_const,Measure.restrict_apply_univ,smul_eq_mul,mul_one]
  exact hpos

theorem lawIdle (r : Run par) (hr : (model par).feasible d r) :
    0 < (r.law {ω | hist 1 ω ∈ seen}).toReal := by
  have ea : ∀ᵐ ω ∂r.law, (ω 0).2 = 0 := by
    apply Filter.Eventually.mono hr.2.2.2.1
    intro ω hw
    funext i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    have h := (hw.1 0).2.1 0
    change 2*(ω 0).2 0 0 + (∑ k : I par, if k<0 then (ω 0).2 k 0 else 0) +
      (∑ k : I par, if 0<k then (ω 0).2 0 k else 0) ≤
      (if (ω 0).1.2.1 = 0 then (if (ω 0).1.2.2 then (0:ℕ)+1 else 0-1) else 0) at h
    change (ω 0).2 0 0 = 0
    split_ifs at h <;> omega
  have eq : {ω | hist 1 ω ∈ seen} =ᵐ[r.law] {ω | obs 0 ω ∈ initial} := by
    apply Filter.Eventually.mono ea
    intro ω e
    change (arrivals 2 (ω 0).1 ∧ (ω 0).2 = 0) = arrivals 2 (ω 0).1
    simp [e]
  rw [measure_congr eq]
  exact lawFirst r hr
theorem lawJoint (r : Run par) (hr : (model par).feasible d r) :
    0 < (r.law {ω | obs 1 ω ∈ joint}).toReal := by
  letI : IsProbabilityMeasure r.law := hr.1
  let A := fun z => {ω | hist 1 ω ∈ seen ∧ arrivals z (ω 1).1}
  let B := {ω | obs 1 ω ∈ joint}
  have sub : A (1/2) ⊆ A 1 ∪ B := by
    rintro ω ⟨h,ha⟩
    rcases lt_or_ge 1 (ω 1).1.1 with h1|h1
    · exact Or.inl ⟨h,h1,ha.2⟩
    · exact Or.inr ⟨h,ha,h1⟩
  have h : (r.law (A 1)).toReal < (r.law (A (1/2))).toReal := by
    dsimp only [A]
    rw [lawNext r hr 1 (by norm_num),lawNext r hr (1/2) (by norm_num)]
    refine mul_lt_mul_of_pos_left ?_ (lawIdle r hr)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (Real.exp_lt_exp.mpr (by norm_num)) (by norm_num)) (by norm_num)
  exact ENNReal.toReal_pos_iff.mpr ⟨by
    by_contra! h0
    have hh := (measure_mono (μ:=r.law) sub).trans (measure_union_le (A 1) B)
    rw [nonpos_iff_eq_zero.mp h0,add_zero] at hh
    exact (not_lt_of_le (ENNReal.toReal_mono (measure_ne_top _ _) hh)) h,
    measure_lt_top _ _⟩

theorem jointPolicy (ω : Path par) (hw : obs 1 ω ∈ joint) :
    ((submitted par).observe d policy).probability 1 (hist 1 ω) (ω 1).1 pair = 1 ∧
    policy 1 (second (ω 0).1.1 ((ω 0).1.1 + (ω 1).1.1)) pair = 0 := by
  have hs : (2:ℝ) < (ω 0).1.1 := hw.1.1.1
  have ht : (1/2:ℝ) < (ω 1).1.1 := hw.2.1.1
  have ht' : (ω 1).1.1 ≤ 1 := hw.2.2
  have ht0 : 0 < (ω 1).1.1 := by linarith
  have hh : hist 1 ω = first (ω 0).1.1 := by
    funext i
    rw [Subsingleton.elim i 0]
    exact Prod.ext (Prod.ext rfl hw.1.1.2) hw.1.2
  have he : (ω 1).1 = ((ω 1).1.1,(0,true)) := Prod.ext rfl hw.2.1.2
  constructor
  · rw [hh,he]
    exact publicReads _ _ (by linarith) ht0 (by linarith)
  · exact scoredReads _ _ ht0

def agrees (r : Run par) :=
  ∀ ω, obs 1 ω ∈ joint → r.policy.probability 1 (hist 1 ω) (ω 1).1 pair =
    ((submitted par).observe d policy).probability 1 (hist 1 ω) (ω 1).1 pair

theorem separates (r : Run par) (hr : (model par).feasible d r) (hag : agrees r) :
    0 < (r.law {ω | obs 1 ω ∈ joint ∧ (ω 1).2 = pair}).toReal := by
  apply lawAct r hr 1 joint jointM pair _ (lawJoint r hr)
  intro ω hw
  exact (hag ω hw).trans (jointPolicy ω hw).1
end
end Clock59


namespace Clock59
noncomputable section
open WholeReference Classical MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The actual second request inside the submitted recursion, after the
    first arrival starts with zero stock and the idle action. -/
def request (h : Hist 0) (s u : ℝ) : Record 1 :=
  let v := next (fun _ => 0) 0 true
  (extend h (0+s) (0,true) v 0,0+s+u,(0,true),next (net v 0) 0 true)

theorem actualRequest (h : Hist 0) (s u : ℝ) :
    request h s u = second s (s+u) := by
  have nextZero : next (fun _ => 0) 0 true = (fun _ => 1) := by
    funext i
    rw [Subsingleton.elim i 0]
    simp [next]
  have nextOne : next (net (fun _ => 1) 0) 0 true = (fun _ => 2) := by
    funext i
    rw [Subsingleton.elim i 0]
    simp [next,net]
  simp [request,second,nextZero,nextOne]
  funext j
  simp [extend]

/-- A positive-mass cylinder under every feasible reference process. Its
    public action and the actual recursion assign opposite probabilities. -/
theorem observableGap :
    (model par).accepts d ∧ (submitted par).feasible d policy ∧
    (submitted par).value d policy = 0 ∧
    (∀ r : Run par, (model par).feasible d r →
      0 < (r.law {ω | obs 1 ω ∈ joint}).toReal ∧
      (agrees r → 0 < (r.law {ω | obs 1 ω ∈ joint ∧ (ω 1).2 = pair}).toReal)) ∧
    ∀ ω, obs 1 ω ∈ joint →
      ((submitted par).observe d policy).probability 1 (hist 1 ω) (ω 1).1 pair = 1 ∧
      ∀ h : Hist 0, policy 1 (request h (ω 0).1.1 (ω 1).1.1) pair = 0 := by
  refine ⟨admitted,offered,scoreZero,fun r hr => ⟨lawJoint r hr,separates r hr⟩,?_⟩
  intro ω hw
  refine ⟨(jointPolicy ω hw).1,?_⟩
  intro h
  rw [actualRequest]
  exact (jointPolicy ω hw).2

/-- A separate strict graph test: global kernel normalization. The positive
    probability result above is independent of this boundary argument. -/
theorem separate : ¬ PlanGraph.Equivalent (model par) (submitted par) := by
  refine PlanGraph.candOnly d policy admitted offered ?_
  rintro ⟨y,hy,h,_⟩
  let w : Path par := fun _ => ((0,(0,true)),0)
  have norm := (hy.2.2.1 0 w).2.2
  change y.policy = (submitted par).observe d policy at h
  rw [h] at norm
  simp [submitted,policy,running,w] at norm

theorem liveSeparation : ¬ (∀ p, PlanGraph.Equivalent (model p) (submitted p)) :=
  fun h => separate (h par)
end
end Clock59


#print axioms Clock59.admitted
#print axioms Clock59.offered
#print axioms Clock59.formula
#print axioms Clock59.scoreZero
#print axioms Clock59.actualRequest
#print axioms Clock59.lawJoint
#print axioms Clock59.jointPolicy
#print axioms Clock59.separates
#print axioms Clock59.observableGap
#print axioms Clock59.liveSeparation
