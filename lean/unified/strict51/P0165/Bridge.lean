import Source
import Fragment
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Grid165
noncomputable section
open WholeReference FiniteP0165
open scoped BigOperators Classical
set_option maxRecDepth 4500
set_option maxHeartbeats 5000000
set_option autoImplicit false

-- Label each manuscript index by the corresponding integer, starting at 1.
def labels (n : ℕ) : Finset ℤ :=
  Finset.univ.image (fun i : Fin n => (i.val : ℤ) + 1)
abbrev Label (n : ℕ) := ↥(labels n)
def code {n : ℕ} (i : Fin n) : Label n :=
  ⟨(i.val : ℤ) + 1, Finset.mem_image.mpr ⟨i, Finset.mem_univ i,rfl⟩⟩
theorem code_injective (n : ℕ) : Function.Injective (@code n) := by
  intro i j h
  have e : (i.val : ℤ) + 1 = (j.val : ℤ) + 1 := congrArg Subtype.val h
  exact Fin.ext (Nat.cast_injective (add_right_cancel e))
theorem code_surjective (n : ℕ) : Function.Surjective (@code n) := by
  intro x
  obtain ⟨i,_,h⟩ := Finset.mem_image.mp x.property
  exact ⟨i, Subtype.ext h⟩
def decode {n : ℕ} (i : Label n) : Fin n := Classical.choose (code_surjective n i)
theorem decode_code {n : ℕ} (i : Fin n) : decode (code i) = i :=
  code_injective n (Classical.choose_spec (code_surjective n (code i)))
theorem label_count (n : ℕ) : (labels n).card = n := by
  have hi : Function.Injective (fun i : Fin n => (i.val : ℤ) + 1) := by
    intro i j h
    exact code_injective n (Subtype.ext h)
  unfold labels
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

def axes : Axes := ⟨labels 1, labels 3, labels 3, labels 4, ∅, labels 1, ∅, labels 1, labels 4⟩
theorem noGen (g : ↥axes.a4) : False := Finset.not_mem_empty _ g.property
theorem noComm (e : ↥axes.a6) : False := Finset.not_mem_empty _ e.property
abbrev L := Label 4
abbrev B := Label 3
def hbus (l : L) : B := code (p165Data.head (decode l))
def tbus (l : L) : B := code (p165Data.tail (decode l))
def inc (b i : B) : ℝ := if b = i then 1 else 0
theorem inc_total (b : B) : ∑ i : B, inc b i = 1 := by
  simp [inc]
theorem inc_dot (b c : B) : (∑ i : B, inc b i * inc c i) = inc c b := by
  rw [Finset.sum_eq_single b]
  · simp [inc]
  · intro i _ h
    simp [inc,Ne.symm h]
  · simp
theorem inc_binary (b i : B) : inc b i = 0 ∨ inc b i = 1 := by
  unfold inc
  split <;> simp
def parallel (l m : L) : ℝ :=
  if ((inc (hbus m) (hbus l) = 1 ∧ inc (tbus m) (tbus l) = 1) ∨
      (inc (tbus m) (hbus l) = 1 ∧ inc (hbus m) (tbus l) = 1)) then 1 else 0
def loopBit (l : L) : ℝ := if decode l ∈ p165Triangle then 1 else 0
def damage (l : L) : ℝ := WholeReference.bit (p165Data.damaged 0 (.inl (decode l)))
def a0 : L := code (0 : Fin 4)
def a3 : L := code (3 : Fin 4)
def first : Label 1 := code (0 : Fin 1)

theorem onLoop : loopBit a0 = 1 := by
  have hmem : (0 : Fin 4) ∈ p165Triangle := by decide
  simp [loopBit,a0,decode_code,hmem]

theorem sameEnds : parallel a0 a3 = 1 := by
  apply if_pos
  left
  have h1 : hbus a3 = hbus a0 := by
    unfold hbus a3 a0
    rw [decode_code, decode_code]
    rfl
  have h2 : tbus a3 = tbus a0 := by
    unfold tbus a3 a0
    rw [decode_code, decode_code]
    rfl
  simp [h1,h2,inc]

-- Existing lines only. No hardening, switches, generators or communication
-- edges. Endpoint, damage, parallel and cycle flags are computed above.
def data : Data axes where
  v0 := fun _ => 1
  v1 := fun _ l => damage l
  v2 := fun _ => 0
  v3 := fun _ => 0
  v4 := fun _ => 0
  v5 := fun _ => 0
  v6 := fun _ _ => 1
  v7 := fun i l => inc (hbus l) i
  v8 := fun i l => inc (tbus l) i
  v9 := fun _ => 1
  v10 := fun _ => 0
  v11 := fun _ => 1
  v12 := fun _ => 0
  v13 := fun _ => 1
  v14 := fun _ _ _ => 0
  v15 := fun _ _ _ => 0
  v16 := fun _ => 1
  v17 := fun _ => 1
  v18 := fun _ => 1
  v19 := fun _ l => loopBit l
  v20 := parallel
  v21 := fun _ _ => 1
  v22 := fun _ _ => 0
  v23 := fun _ _ => 0
  v24 := fun _ _ => 1
  v25 := fun _ _ => 1
  v26 := fun _ => 0
  v27 := fun _ => 1
  v28 := fun _ => 1
  v29 := fun _ => 1
  v30 := fun _ => 1
  v31 := fun _ g => (noGen g).elim
  v32 := fun g => (noGen g).elim
  v33 := fun g => (noGen g).elim
  v34 := fun g => (noGen g).elim
  v35 := fun g => (noGen g).elim
  v36 := fun g => (noGen g).elim
  v37 := fun g => (noGen g).elim
  v38 := fun e => (noComm e).elim
  v39 := fun _ e => (noComm e).elim
  v40 := fun e => (noComm e).elim
  v41 := fun _ e => (noComm e).elim
  v42 := fun _ e => (noComm e).elim
  v43 := fun _ => 0
  v44 := fun _ => 1
  v45 := fun e => (noComm e).elim
  v46 := fun e => (noComm e).elim
  v47 := fun _ _ => 0
  v48 := fun _ _ => 0
  v49 := fun _ => 0
  v50 := p165Size.polygon
  v51 := fun t => (rotate p165Data.cosStep p165Data.sinStep ((decode (n:=4) t).val+1)).2 -
      (rotate p165Data.cosStep p165Data.sinStep (decode (n:=4) t).val).2
  v52 := fun t => (rotate p165Data.cosStep p165Data.sinStep ((decode (n:=4) t).val+1)).1 -
      (rotate p165Data.cosStep p165Data.sinStep (decode (n:=4) t).val).1
  v53 := p165Data.sinStep

theorem domain : (realModel axes).accepts data := by
  change inputs data ∧ defined data
  refine ⟨?_,trivial⟩
  unfold inputs
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro l i h
    have hne : hbus l ≠ tbus l := by
      intro hh
      exact (p165Accepted.2.2.2.1 (decode (n:=4) l)).1 (code_injective _ hh)
    have h₁ : inc (hbus l) i = 1 := h.1
    have h₂ : inc (tbus l) i = 1 := h.2
    by_cases hh : hbus l = i
    · by_cases ht : tbus l = i
      · exact hne (hh.trans ht.symm)
      · simp [inc,ht] at h₂
    · simp [inc,hh] at h₁
  · exact ⟨fun l => ⟨inc_total (hbus l),inc_total (tbus l)⟩,
        fun e => (noComm e).elim,fun g => (noGen g).elim⟩
  · refine ⟨?_,fun _ => ?_⟩
    · change (∑ _i : Label 1, (1:ℝ)) = 1
      simp [Fintype.card_coe,label_count,Label]
    · norm_num [data]
  · intro o
    change 1 ≤ ∑ l : L, loopBit l
    have h : ∀ l : L, l ∈ Finset.univ → 0 ≤ loopBit l := by
      intro l _
      unfold loopBit
      split <;> norm_num
    exact onLoop ▸ Finset.single_le_sum h (Finset.mem_univ a0)
  · exact ⟨fun g => (noGen g).elim,fun g => (noGen g).elim⟩
  · norm_num [row008,data]
  · norm_num [row009,data]
  · intro l k
    change (0:ℝ) = 0 - min
      (0 - (((∑ i : B, inc (hbus l) i * 1) * (∑ i : B, inc (hbus l) i * 1)) -
        ((∑ i : B, inc (tbus l) i * 1) * (∑ i : B, inc (tbus l) i * 1))))
      (0 - (((∑ i : B, inc (tbus l) i * 1) * (∑ i : B, inc (tbus l) i * 1)) -
        ((∑ i : B, inc (hbus l) i * 1) * (∑ i : B, inc (hbus l) i * 1))))
    simp only [mul_one, inc_total]
    norm_num
  · simp [row011,data]
  · intro l m
    simp only [data]
    erw [inc_dot, inc_dot, inc_dot, inc_dot]
    rfl
  · refine ⟨?_,fun _ e => (noComm e).elim,?_,fun _ _ => Or.inr rfl,
        fun i l => ⟨inc_binary (hbus l) i,inc_binary (tbus l) i⟩,?_,?_⟩
    · intro s l
      change damage l = 0 ∨ damage l = 1
      unfold damage
      cases p165Data.damaged 0 (Sum.inl (decode (n:=4) l)) <;> simp [WholeReference.bit]
    · intro l
      exact ⟨Or.inr rfl,Or.inl rfl,Or.inl rfl,Or.inl rfl,Or.inl rfl⟩
    · intro o l
      change loopBit l = 0 ∨ loopBit l = 1
      unfold loopBit
      split <;> simp
    · intro l m
      change parallel l m = 0 ∨ parallel l m = 1
      unfold parallel
      split <;> simp
  · exact ⟨fun _ _ => Or.inr rfl,fun _ => Or.inl rfl,fun g => (noGen g).elim,
         fun g => (noGen g).elim,fun _ g => (noGen g).elim,fun e => (noComm e).elim,
         fun _ e => (noComm e).elim,fun _ => ⟨Or.inl rfl,Or.inr rfl⟩,
         fun g => (noGen g).elim,fun _ _ => Or.inl rfl⟩
  · refine ⟨?_,fun g => (noGen g).elim⟩
    intro l k _
    constructor
    · change (∑ i : B, inc (hbus l) i * 1) = 1
      simp only [mul_one, inc_total]
    · change (∑ i : B, inc (tbus l) i * 1) = 1
      simp only [mul_one, inc_total]
  · change (((labels 4).card:ℝ) = ((4:ℕ):ℝ)) ∧ ((4:ℕ):ℝ) ≥ 1
    norm_num [label_count]
  · refine ⟨?_,fun g => (noGen g).elim,fun e => (noComm e).elim,?_,?_⟩
    · intro l
      norm_num [data]
    · intro i k
      norm_num [data]
    · intro k
      norm_num [data]

theorem empty (x : FiniteP0165.Decision axes) : ¬ FiniteP0165.feasible data x := by
  intro hx
  have hd0 : data.v1 first a0 = 1 := by
    change damage a0 = 1
    unfold damage a0
    rw [decode_code]
    rfl
  have hd3 : data.v1 first a3 = 0 := by
    change damage a3 = 0
    unfold damage a3
    rw [decode_code]
    rfl
  have hbinary := (hx.1 first a0).2.2.1
  have live := hx.2.2.2.2.2.1 first a3 ⟨rfl,hd3⟩
  have lost := hx.2.2.2.2.2.2.1 first a0 hd0
  have hard := hx.2.2.2.2.2.2.2.1 first a0 rfl
  have use := hx.2.2.2.2.2.2.2.2.2.2.1 first a3
  have connected := hx.2.2.2.2.2.2.2.2.2.2.2.2.1 first
  have cmp := hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 first first a0 a3 ⟨onLoop,sameEnds⟩
  have bound := (hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 a3).2.1
  change x.v55 a3 ≤ 0 at bound
  change x.v62 first a3 ≤ 0 + x.v55 a3 at use
  rw [connected a3, connected a0, live, lost, hard] at cmp
  rcases hbinary with h | h <;> linarith only [cmp, bound, use, h]

def gold : ModelJudge.Model Unit (Plan p165Size) ℝ where
  Raw := fun _ => (model p165Size).Raw p165Data
  accepts := fun _ => (model p165Size).accepts p165Data
  feasible := fun _ => (model p165Size).feasible p165Data
  observe := fun _ => (model p165Size).observe p165Data
  value := fun _ => (model p165Size).value p165Data
  sense := (model p165Size).sense

-- Observe the investment decisions only, hiding scenario recourse.
def observe (x : FiniteP0165.Decision axes) : Plan p165Size where
  build := fun e => match e with
    | .inl l => decide (x.v54 (code l) = 1)
    | .inr w => Fin.elim0 w
  harden := fun e => match e with
    | .inl l => decide (x.v56 (code l) = 1)
    | .inr w => Fin.elim0 w
  switch := fun l => decide (x.v55 (code l) = 1)
  gen := fun g => Fin.elim0 g

def submission (π : FiniteP0165.Decision axes → Plan p165Size) :
    ModelJudge.Model Unit (Plan p165Size) ℝ where
  Raw := fun _ => (realModel axes).Raw data
  accepts := fun _ => (realModel axes).accepts data
  feasible := fun _ => (realModel axes).feasible data
  observe := fun _ => π
  value := fun _ => (realModel axes).value data
  sense := (realModel axes).sense

theorem everyProjection (π : FiniteP0165.Decision axes → Plan p165Size) :
    ¬ PlanGraph.Strict.AllFeasible gold (submission π) := by
  intro h
  have eq := PlanGraph.Strict.allFeasible_iff.mp h
  have missing := (eq.2 () p165Accepted p165Plan 0).mp p165Reachable
  obtain ⟨x,hx,_,_⟩ := missing
  exact empty x hx

end
end Grid165

theorem strictResult : ¬ PlanGraph.Strict.AllFeasible Grid165.gold
    (Grid165.submission Grid165.observe) := Grid165.everyProjection _

#print axioms Grid165.domain
#print axioms Grid165.everyProjection
#print axioms strictResult
