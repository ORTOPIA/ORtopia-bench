import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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
open CompleteCareAction
open scoped BigOperators
namespace Care
set_option maxHeartbeats 300000

-- Semi-infinite linear certificate. Cost can be continuous; only the column of
-- coefficients needs finite range. There is no discretization of the cost.
section Eliminate
variable {ι : Type} [DecidableEq ι]
abbrev Vec (ι : Type) := ι → ℝ
def lin (s : Finset ι) (v x : Vec ι) := ∑ i ∈ s, v i * x i
def combine (j : ι) (x z : Vec ι) : Vec ι := fun i => x j * z i + (-z j) * x i

theorem eliminate (A : Vec ι → ℝ → Prop)
    (combineOK : ∀ j x z a b, 0 ≤ x j → z j ≤ 0 → A x a → A z b →
      A (combine j x z) (x j * b + (-z j) * a))
    (r : ℝ)
    (pos : ∀ x c, A x c → (∀ i, 0 ≤ x i) → 0 ≤ c)
    (s : Finset ι) (X : Set (Vec ι)) (fin : X.Finite)
    (other : ∀ x ∈ X, ∀ i, i ∉ s → 0 ≤ x i) :
    ∃ v : Vec ι, (∀ i, 0 ≤ v i) ∧ ∀ x ∈ X, ∀ c, A x c → r ≤ c → lin s v x ≤ c := by
  induction s using Finset.induction_on generalizing X r with
  | empty =>
    refine ⟨fun _ => 0,fun _ => le_rfl,?_⟩
    intro x hx c hc hcr
    simpa [lin] using pos x c hc (fun i => other x hx i (Finset.not_mem_empty _))
  | @insert j s hj ih =>
    let P := {x ∈ X | 0 ≤ x j}
    let N := {x ∈ X | x j ≤ 0}
    let Z := P ∪ Set.image2 (combine j) P N
    have fp : P.Finite := fin.subset (fun _ h => h.1)
    have fn : N.Finite := fin.subset (fun _ h => h.1)
    have fz : Z.Finite := fp.union (Set.Finite.image2 _ fp fn)
    have outside : ∀ x ∈ Z, ∀ i, i ∉ s → 0 ≤ x i := by
      intro x hx i hi
      by_cases eq : i = j
      · subst i
        rcases hx with h|⟨u,hu,v,hv,rfl⟩
        · exact h.2
        · unfold combine; apply le_of_eq; ring
      · have hh : i ∉ insert j s := by simp [eq,hi]
        rcases hx with h|⟨u,hu,v,hv,rfl⟩
        · exact other x h.1 i hh
        · exact add_nonneg (mul_nonneg hu.2 (other _ hv.1 i hh))
            (mul_nonneg (neg_nonneg.mpr hv.2) (other _ hu.1 i hh))
    let f := fun x z : Vec ι => x j * r + (-z j) * r
    obtain ⟨r',hr⟩ := (Set.Finite.image2 f fin fin).insert r |>.bddBelow
    have hr' : r' ≤ r := hr (Set.mem_insert _ _)
    obtain ⟨v,hv,hz⟩ := ih r' Z fz outside
    let threshold := r
    let S := {r : ℝ | r = 0 ∨ ∃ x ∈ X, x j < 0 ∧ ∃ c, A x c ∧ threshold ≤ c ∧ r = (c - lin s v x)/x j}
    have mem : (0:ℝ) ∈ S := .inl rfl
    have ne : S.Nonempty := ⟨_,mem⟩

    have bs : BddAbove S := by
      let f := fun x : Vec ι => (threshold - lin s v x)/x j
      obtain ⟨b,hb⟩ := (fin.image f).insert 0 |>.bddAbove
      refine ⟨b,?_⟩
      intro r hr
      rcases hr with rfl|⟨x,hx,hn,c,hc,hcl,rfl⟩
      · exact hb (Set.mem_insert _ _)
      · apply le_trans _ (hb (Set.mem_insert_of_mem _ (show f x ∈ f '' X from ⟨x,hx,rfl⟩)))
        dsimp only [f]
        apply (div_le_iff_of_neg hn).mpr
        rw [div_mul_cancel₀ _ hn.ne]
        exact sub_le_sub_right hcl _
    let u := sSup S
    have hu : 0 ≤ u := le_csSup bs mem
    refine ⟨Function.update v j u,?_,?_⟩
    · intro i
      by_cases hh : i = j
      · subst i; simpa using hu
      · rw [Function.update_noteq hh]; exact hv i
    intro x hx c hc hcr
    have e : lin (insert j s) (Function.update v j u) x = u*x j + lin s v x := by
      unfold lin
      rw [Finset.sum_insert hj,Function.update_same]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Function.update_noteq (show i ≠ j from fun h => hj (h ▸ hi))]
    rw [e]
    rcases lt_trichotomy (x j) 0 with hn|he|hp
    · have hl : (c - lin s v x)/x j ≤ u := le_csSup bs (show (c - lin s v x)/x j ∈ S from
        .inr ⟨x,hx,hn,c,hc,hcr,rfl⟩)
      exact (le_sub_iff_add_le).mp ((div_le_iff_of_neg hn).mp hl)
    · rw [he,mul_zero,zero_add]
      exact hz x (.inl ⟨hx,he.ge⟩) c hc (hr'.trans hcr)
    · apply le_sub_iff_add_le.mp
      apply (le_div_iff hp).mp
      apply csSup_le ne
      intro r hr
      rcases hr with rfl|⟨z,hz',hn,b,hb,hbr,rfl⟩
      · exact div_nonneg (sub_nonneg.mpr (hz x (.inl ⟨hx,hp.le⟩) c hc (hr'.trans hcr))) hp.le
      · have he := hz (combine j x z) (.inr ⟨x,⟨hx,hp.le⟩,z,⟨hz',hn.le⟩,rfl⟩)
          _ (combineOK j x z c b hp.le hn.le hc hb)
          ((hr (Set.mem_insert_of_mem _ (show f x z ∈ Set.image2 f X X from ⟨x,hx,z,hz',rfl⟩))).trans
            (add_le_add (mul_le_mul_of_nonneg_left hbr hp.le)
              (mul_le_mul_of_nonneg_left hcr (neg_nonneg.mpr hn.le))))
        have eq : lin s v (combine j x z) = x j * lin s v z + (-z j)*lin s v x := by
          unfold lin combine
          rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (by intros; ring)
        rw [eq] at he
        rw [div_le_iff_of_neg hn]
        rw [div_mul_eq_mul_div]
        apply (div_le_iff hp).mpr
        linarith only [he]
end Eliminate


variable {p : GParam}
abbrev Idx (p : GParam) := (Σ (_ : T p), Σ k : K p, L p × J p k) ⊕ (K p × L p)
def col (d : Input p) (z : Pair p) : Vec (Idx p)
  | .inl ⟨t,k,l,j⟩ => dx d z t k l j
  | .inr (k,l) => dy d z k l
def goal (d : Input p) : Vec (Idx p)
  | .inl ⟨t,k,_,j⟩ => target d t k j
  | .inr (k,l) => arrival d k l
def bid (v : Prices p) : Vec (Idx p)
  | .inl ⟨t,k,l,j⟩ => v.scheduled t k l j
  | .inr (k,l) => v.referrals k l
def newBid (v : Vec (Idx p)) (b : ℝ) : Prices p :=
  ⟨b,fun t k l j => v (.inl ⟨t,k,l,j⟩),fun k l => v (.inr (k,l))⟩
theorem bidNew (v : Vec (Idx p)) (b : ℝ) : bid (newBid v b) = v := by
  funext i
  rcases i with ⟨t,k,l,j⟩|⟨k,l⟩ <;> rfl
def dot (v x : Vec (Idx p)) := ∑ i, v i * x i
theorem expand (v x : Vec (Idx p)) : dot v x =
    (∑ t, ∑ k, ∑ l, ∑ j, v (.inl ⟨t,k,l,j⟩)*x (.inl ⟨t,k,l,j⟩)) +
    (∑ k, ∑ l, v (.inr (k,l))*x (.inr (k,l))) := by
  simp only [dot,Fintype.sum_sum_type,← Finset.univ_sigma_univ,Finset.sum_sigma,Fintype.sum_prod_type]
theorem priceEq (d : Input p) (v : Prices p) :
    dualScore d v = v.base + dot (bid v) (goal d) := by
  rw [expand,← add_assoc]; rfl
abbrev member (d : Input p) (z : Pair p) := stockOK d z.1 ∧ actOK d z.1 z.2
theorem dualEq (d : Input p) (v : Prices p) :
    pricesOK d v ↔ (∀ i, 0 ≤ bid v i) ∧
      ∀ z, member d z → (1-d.gamma)*v.base + dot (bid v) (col d z) ≤ immediate d z.2 := by
  constructor
  · intro h
    constructor
    · rintro (⟨t,k,l,j⟩|⟨k,l⟩)
      · exact h.1 t k l j
      · exact h.2.1 k l
    · intro z hz
      rw [expand,← add_assoc]
      exact h.2.2 _ _ hz.1 hz.2
  · rintro ⟨hv,h⟩
    refine ⟨fun t k l j => hv (.inl ⟨t,k,l,j⟩),fun k l => hv (.inr (k,l)),?_⟩
    intro s a hs ha
    have g := h (s,a) ⟨hs,ha⟩
    rw [expand,← add_assoc] at g
    exact g

abbrev Discrete (d : Input p) :=
  ((t : T p) → (k : K p) → (l : L p) → (j : J p k) → Fin (d.xbound t k l j+1)) ×
  ((k : K p) → (l : L p) → Fin (d.ybound k l+1)) ×
  (T p → (k : K p) → (l : L p) → Fin (d.ybound k l+1))
def strip (d : Input p) (u : Discrete d) : Pair p :=
  (⟨fun t k l j => (u.1 t k l j).val,fun k l => (u.2.1 k l).val⟩,
   ⟨fun _ _ => 0,fun _ _ => 0,fun t k l => (u.2.2 t k l).val,fun _ _ => false,fun _ => false,
     fun _ => 0,0,0,0⟩)
theorem boundedAssign {d : Input p} {z : Pair p} (hz : member d z) (t : T p) (k : K p) (l : L p) :
    z.2.assign t k l ≤ d.ybound k l := by
  have hb := hz.1.2 k l
  rw [← (hz.2.1 k l).1] at hb
  exact (Finset.single_le_sum (f:=fun u => z.2.assign u k l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans
    ((Nat.le_add_left _ _).trans hb)
theorem finiteCols (d : Input p) :
    (Set.range (fun u : Discrete d => col d (strip d u))).Finite ∧
    ∀ z, member d z → col d z ∈ Set.range (fun u : Discrete d => col d (strip d u)) := by
  refine ⟨Set.finite_range _,?_⟩
  intro z hz
  refine ⟨(fun t k l j => ⟨z.1.caseload t k l j,Nat.lt_succ.mpr (hz.1.1 t k l j).1⟩,
    fun k l => ⟨z.1.referrals k l,Nat.lt_succ.mpr (hz.1.2 k l)⟩,
    fun t k l => ⟨z.2.assign t k l,Nat.lt_succ.mpr (boundedAssign hz t k l)⟩),?_⟩
  funext i
  rcases i with ⟨t,k,l,j⟩|⟨k,l⟩
  · simp only [col,dx,nextX,strip]
  · rfl


def flow (d : Input p) (b : Weights p) (m : ℝ) (t : Vec (Idx p)) (c : ℝ) :=
  (∀ z, 0 ≤ b z ∧ (b z ≠ 0 → member d z)) ∧ HasSum b m ∧
  HasSum (fun z => b z * immediate d z.2) c ∧
  ∀ i, HasSum (fun z => b z * col d z i) (t i)
theorem flows {d : Input p} {b : Weights p} (hb : weightsOK d b) :
    ∃ m t, flow d b m t (calibration d b) ∧ (1-d.gamma)*m = 1 ∧ ∀ i, goal d i ≤ t i := by
  refine ⟨_,fun i => ∑' z, b z * col d z i,⟨hb.1,hb.2.1.hasSum,hb.2.2.1.hasSum,?_⟩,hb.2.2.2.1,?_⟩
  · rintro (⟨t,k,l,j⟩|⟨k,l⟩)
    · exact (hb.2.2.2.2.1 t k l j).1.hasSum
    · exact (hb.2.2.2.2.2 k l).1.hasSum
  · rintro (⟨t,k,l,j⟩|⟨k,l⟩)
    · exact (hb.2.2.2.2.1 t k l j).2
    · exact (hb.2.2.2.2.2 k l).2
theorem feasibleWeights {d : Input p} {b : Weights p} {m c : ℝ} {t : Vec (Idx p)}
    (hb : flow d b m t c) (hm : (1-d.gamma)*m = 1) (ht : ∀ i, goal d i ≤ t i) :
    weightsOK d b := by
  refine ⟨hb.1,hb.2.1.summable,hb.2.2.1.summable,by rw [hb.2.1.tsum_eq,hm],?_,?_⟩
  · intro u k l j
    have h := hb.2.2.2 (.inl ⟨u,k,l,j⟩)
    exact ⟨h.summable,(ht _).trans h.tsum_eq.ge⟩
  · intro k l
    have h := hb.2.2.2 (.inr (k,l))
    exact ⟨h.summable,(ht _).trans h.tsum_eq.ge⟩
theorem gammaLt {d : Input p} {b : Weights p} (hb : weightsOK d b) : d.gamma < 1 := by
  by_contra hn
  have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hn))
    (tsum_nonneg (fun z => (hb.1 z).1))
  rw [hb.2.2.2.1] at hh
  exact not_le.mpr zero_lt_one hh

theorem weak {d : Input p} {b : Weights p} {v : Prices p} (hb : weightsOK d b) (hv : pricesOK d v) :
    dualScore d v ≤ calibration d b := by
  obtain ⟨m,t,hb,hm,ht⟩ := flows hb
  obtain ⟨hp,hc⟩ := (dualEq d v).mp hv
  have dotS : HasSum (fun z => ∑ i, bid v i * (b z * col d z i)) (dot (bid v) t) :=
    hasSum_sum (f := fun i z => bid v i * (b z * col d z i)) (a:=fun i => bid v i * t i)
      (fun i _ => (hb.2.2.2 i).mul_left (bid v i))
  have hh : (1-d.gamma)*v.base*m + dot (bid v) t ≤ calibration d b := by
    apply hasSum_le _ ((hb.2.1.mul_left ((1-d.gamma)*v.base)).add dotS) hb.2.2.1
    intro z
    by_cases he : b z = 0
    · simp [he]
    · apply le_trans _ (mul_le_mul_of_nonneg_left (hc z ((hb.1 z).2 he)) (hb.1 z).1)
      apply le_of_eq
      rw [mul_add]
      congr 1
      · ring
      · rw [dot,Finset.mul_sum]
        exact Finset.sum_congr rfl (by intros;ring)
  have he : (1-d.gamma)*v.base*m = v.base := by
    rw [mul_right_comm,hm,one_mul]
  rw [he] at hh
  rw [priceEq]
  exact le_trans (add_le_add_left (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (ht i) (hp i))) _) hh

theorem flowScale {d : Input p} {b : Weights p} {m c : ℝ} {t : Vec (Idx p)}
    (hb : flow d b m t c) {r : ℝ} (hr : 0 ≤ r) :
    flow d (fun z => r*b z) (r*m) (fun i => r*t i) (r*c) := by
  refine ⟨fun z => ⟨mul_nonneg hr (hb.1 z).1,fun he =>
    (hb.1 z).2 (fun h => he (by simp only [h,mul_zero]))⟩,hb.2.1.mul_left _,?_,?_⟩
  · simpa only [mul_assoc] using hb.2.2.1.mul_left r
  · intro i;simpa only [mul_assoc] using (hb.2.2.2 i).mul_left r
theorem flowAdd {d : Input p} {b b' : Weights p} {m c m' c' : ℝ} {t t' : Vec (Idx p)}
    (hb : flow d b m t c) (hc : flow d b' m' t' c') :
    flow d (fun z => b z+b' z) (m+m') (fun i => t i+t' i) (c+c') := by
  refine ⟨fun z => ⟨add_nonneg (hb.1 z).1 (hc.1 z).1,?_⟩,hb.2.1.add hc.2.1,?_,?_⟩
  · intro hh
    by_cases he : b z = 0
    · exact (hc.1 z).2 (fun hz => hh (by simp only [he,hz,add_zero]))
    · exact (hb.1 z).2 he
  · simpa only [add_mul] using hb.2.2.1.add hc.2.2.1
  · intro i;simpa only [add_mul] using (hb.2.2.2 i).add (hc.2.2.2 i)
theorem atom {d : Input p} {z : Pair p} (hz : member d z) :
    flow d (fun x => if x = z then 1 else 0) 1 (col d z) (immediate d z.2) := by
  refine ⟨?_,hasSum_ite_eq z 1,?_,?_⟩
  · intro x
    by_cases hh : x = z
    · subst x; simp; exact hz
    · simp [hh]
  · convert hasSum_ite_eq z (immediate d z.2) using 1
    funext x
    by_cases hh : x = z <;> simp [hh]
  · intro i
    convert hasSum_ite_eq z (col d z i) using 1
    funext x
    by_cases hh : x = z <;> simp [hh]

def relation (d : Input p) (M : ℝ) (x : Vec (Idx p)) (r : ℝ) :=
  ∃ b m t c, flow d b m t c ∧ x = (fun i => t i - (1-d.gamma)*m*goal d i) ∧
    r = c - (1-d.gamma)*m*M
theorem conic (d : Input p) (M : ℝ) (j : Idx p) (x z : Vec (Idx p)) (a b : ℝ) (h : 0 ≤ x j)
    (h' : z j ≤ 0) (ha : relation d M x a) (hb : relation d M z b) :
    relation d M (combine j x z) (x j*b + (-z j)*a) := by
  obtain ⟨B,m,t,c,hB,he,hc⟩ := ha
  obtain ⟨B',m',t',c',hB',he',hc'⟩ := hb
  refine ⟨_,_,_,_,flowAdd (flowScale hB' h) (flowScale hB (neg_nonneg.mpr h')),?_,?_⟩
  · funext i
    unfold combine
    rw [he,he']
    ring
  · rw [hc,hc'];ring
theorem positive {d : Input p} {M : ℝ} (hg : d.gamma < 1)
    (hM : ∀ b, weightsOK d b → M ≤ calibration d b) (x : Vec (Idx p)) (r : ℝ)
    (hr : relation d M x r) (hx : ∀ i, 0 ≤ x i) : 0 ≤ r := by
  obtain ⟨b,m,t,c,hb,rfl,rfl⟩ := hr
  have hm : 0 ≤ m := by rw [← hb.2.1.tsum_eq]; exact tsum_nonneg (fun z => (hb.1 z).1)
  rcases hm.eq_or_lt with he|hp
  · have hb0 : b = 0 := by
      funext z
      have hle : b z ≤ m := by
        apply hasSum_le _ (hasSum_ite_eq z (b z)) hb.2.1
        intro i; by_cases h : i = z
        · subst i; simp
        · rw [if_neg h];exact (hb.1 i).1
      rw [← he] at hle
      exact le_antisymm hle (hb.1 z).1
    have hc := hb.2.2.1.tsum_eq
    simp [hb0] at hc
    simp [← he,← hc]
  · have hp' := mul_pos (sub_pos.mpr hg) hp
    have hs := flowScale hb (inv_pos.mpr hp').le
    have hm' : (1-d.gamma)*(((1-d.gamma)*m)⁻¹*m) = 1 := by
      rw [mul_comm _ m,← mul_assoc,mul_inv_cancel hp'.ne']
    have ht : ∀ i, goal d i ≤ ((1-d.gamma)*m)⁻¹ * t i := by
      intro i
      rw [inv_mul_eq_div,le_div_iff hp',mul_comm]
      exact sub_nonneg.mp (hx i)
    have h := hM _ (feasibleWeights hs hm' ht)
    rw [calibration,hs.2.2.1.tsum_eq,inv_mul_eq_div,le_div_iff hp',mul_comm] at h
    exact sub_nonneg.mpr h


def shift (d : Input p) (x : Vec (Idx p)) := fun i => x i - (1-d.gamma)*goal d i
theorem shiftEq (d : Input p) (v x : Vec (Idx p)) :
    lin Finset.univ v (shift d x) = dot v x - (1-d.gamma) * dot v (goal d) := by
  unfold lin shift dot
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (by intros; ring)
theorem multiplier {d : Input p} {v : Prices p} {M : ℝ} (hg : d.gamma < 1)
    (hM : ∀ b, weightsOK d b → M ≤ calibration d b) (hv : pricesOK d v) :
    ∃ u, pricesOK d u ∧ dualScore d u = M := by
  let Y := Set.range (fun r : Discrete d => col d (strip d r))
  let f := fun x : Vec (Idx p) => (1-d.gamma)*v.base + dot (bid v) x - (1-d.gamma)*M
  have fin : Y.Finite := (finiteCols d).1
  obtain ⟨r,hr⟩ := (fin.image f).bddBelow
  obtain ⟨y,hy,lower⟩ := eliminate (relation d M) (conic d M) r (positive hg hM) Finset.univ
    (shift d '' Y) (fin.image (shift d)) (fun _ _ i hi => (hi (Finset.mem_univ _)).elim)
  refine ⟨newBid y (M - dot y (goal d)),?_,?_⟩
  · rw [dualEq,bidNew]
    refine ⟨hy,?_⟩
    intro z hz
    have hm : col d z ∈ Y := (finiteCols d).2 z hz
    have h0 : r ≤ immediate d z.2 - (1-d.gamma)*M :=
      (hr (show f (col d z) ∈ f '' Y from ⟨_,hm,rfl⟩)).trans
        (sub_le_sub_right (((dualEq d v).mp hv).2 z hz) _)
    have rel : relation d M (shift d (col d z)) (immediate d z.2 - (1-d.gamma)*M) := by
      refine ⟨_,_,_,_,atom hz,?_,?_⟩ <;> simp only [mul_one] <;> rfl
    have hh := lower _ ⟨_,hm,rfl⟩ _ rel h0
    rw [shiftEq] at hh
    change (1-d.gamma)*(M - dot y (goal d)) + _ ≤ _
    linarith only [hh]
  · rw [priceEq,bidNew]
    exact sub_add_cancel _ _
theorem strong {d : Input p} {b : Weights p} {v : Prices p} (hb : weightsOK d b) (hv : pricesOK d v)
    (hmin : ∀ c, weightsOK d c → calibration d b ≤ calibration d c)
    (hmax : ∀ u, pricesOK d u → dualScore d u ≤ dualScore d v) :
    dualScore d v = calibration d b := by
  obtain ⟨u,hu,eq⟩ := multiplier (gammaLt hb) hmin hv
  exact le_antisymm (weak hb hv) (eq ▸ hmax u hu)


-- Exact decomposition of the serialized submission, including the closure
-- guard. The manuscript states this guard only for continuing operation.
abbrev Data (p : GParam) := Result p × (Pair p → Prop) ×
  (Pair p → T p → K p → L p → ℕ → ℝ) × (Pair p → ℝ)
def busy (s : State p) (a : Action p) (k : K p) (l : L p) :=
  (∑ j, (s.caseload 0 k l j:ℝ)) + (a.assign 0 k l:ℝ)
def agency (d : Input p) (s : State p) (a : Action p) :=
  (∀ k l, (a.reject k l:ℝ) + (∑ t, (a.assign t k l:ℝ)) = (s.referrals k l:ℝ) ∧
    (a.reject k l:ℝ) ≤ (s.referrals k l:ℝ) ∧
    (∀ t : T p, if t.val+1 ≤ d.waitDays k then a.assign t k l ≤ s.referrals k l else a.assign t k l = 0) ∧
    (a.divert k l:ℝ) ≤ busy s a k l) ∧
  ((∀ l, (∑ k, (busy s a k l - (a.divert k l:ℝ))) ≤ d.bigM*bit (a.select l) ∧
    0 ≤ a.accumulated l ∧ d.drive none (some l) ≤ a.accumulated l ∧
    a.accumulated l + d.drive (some l) none ≤ a.travel+d.bigM*(1-bit (a.select l))) ∧
  (∀ i j, i ≠ j → a.accumulated j+d.drive (some j) (some i) ≤
    a.accumulated i+d.bigM*(2+bit (a.precedes i j)-bit (a.select i)-bit (a.select j)))) ∧
  0 ≤ a.travel ∧ a.tour=a.travel+(∑ k, ∑ l, d.service k*(busy s a k l - (a.divert k l:ℝ))) ∧
  (0 ≤ a.tour ∧ a.tour ≤ d.maxShift+a.overtime) ∧ (0 ≤ a.overtime ∧ a.overtime ≤ d.maxOvertime)
def trials (s : State p) (a : Action p) (k : K p) (l : L p) (j : J p k) :=
  (∑ r : J p k, if r.val+1 = j.val then (s.caseload 0 k l r:ℝ) else 0) +
  (if j.val = 1 then (a.assign 0 k l:ℝ) else 0)
def shiftDay (d : Input p) (s : State p) (a : Action p) (t : T p) (k : K p) (l : L p) (j : J p k) :=
  ∑ u : T p, if u.val = t.val+1 then (if j.val=0 then
    (if t.val+1 < d.waitDays k then (s.caseload u k l j:ℝ)+(a.assign u k l:ℝ) else 0)
    else (if t.val+1 < d.gap k then (s.caseload u k l j:ℝ) else 0)) else 0
def future (d : Input p) (s : State p) (a : Action p) (t : T p) (k : K p) (l : L p) (j : J p k) :=
  if j.val ≥ 1 ∧ t.val+1 = d.gap k then
    trials s a k l j * (tail d k (j.val+1)/tail d k j.val) else shiftDay d s a t k l j
def charge (d : Input p) (a : Action p) :=
  (∑ k, ∑ l, (d.rejectWeight*(∑ j : J p k, ((j.val:ℝ)+1)*d.visitMass k j)*d.service k*(a.reject k l:ℝ) +
    d.divertWeight*d.service k*(a.divert k l:ℝ))) + d.overtimeWeight*a.overtime + d.travelWeight*a.travel
abbrev dom (x : Data p) := x.2.1
abbrev fut (x : Data p) := x.2.2.1
abbrev imm (x : Data p) := x.2.2.2
def closure (d : Input p) (x : Data p) :=
  (∀ k l n, d.referralMass k l n > 0 → n ≤ d.ybound k l) ∧
  ∀ s a (t : T p) k l (j : J p k), dom x (s,a) →
    (if j.val ≥ 1 ∧ t.val+1 = d.gap k then
      (if tail d k (j.val+1)/tail d k j.val > 0 then trials s a k l j else 0)
      else shiftDay d s a t k l j) ≤ (d.xbound t k l j:ℝ)
def report (d : Input p) (x : Data p) (a : Action p) :=
  imm x (d.observed,a) + d.gamma*(x.1.prices.base+
    (∑ t, ∑ k, ∑ l, ∑ j : J p k, x.1.prices.scheduled t k l j*fut x (d.observed,a) t k l j.val)+
    (∑ k, ∑ l, x.1.prices.referrals k l*arrival d k l))
def net (x : Data p) := ∑' z, if dom x z then x.1.weights z * imm x z else 0
def refVal (d : Input p) (t : T p) (k : K p) (j : J p k) :=
  if ¬ (if j.val=0 then t.val+1 ≥ d.waitDays k else t.val+1 > d.gap k) then d.relevance else 0
def md (d : Input p) (x : Data p) (z : Pair p) (t : T p) (k : K p) (l : L p) (j : J p k) :=
  (z.1.caseload t k l j:ℝ) - d.gamma*fut x z t k l j.val
def rows (c : Prop) (d : Input p) (x : Data p) :=
  stockOK d d.observed ∧
  (∀ s a, dom x (s,a) ↔ stockOK d s ∧ agency d s a) ∧
  (∀ (t : T p) k (j : J p k), j.val ≥ 1 ∧ t.val+1 = d.gap k → 0 < tail d k j.val) ∧
  (∀ s a t k l (j : J p k), dom x (s,a) → fut x (s,a) t k l j.val = future d s a t k l j) ∧
  c ∧ (∀ s a, dom x (s,a) → imm x (s,a) = charge d a) ∧
  (d.gamma < 1 ∧ (∀ z, dom x z → 0 ≤ x.1.weights z) ∧
    (1-d.gamma)*(∑' z, if dom x z then x.1.weights z*1 else 0) = 1) ∧
  (∀ t k l j, (∑' z, if dom x z then x.1.weights z*md d x z t k l j else 0) ≥ refVal d t k j) ∧
  (∀ k l, (∑' z, if dom x z then x.1.weights z*dy d z k l else 0) ≥ arrival d k l) ∧
  ((∀ t k l j, 0 ≤ x.1.prices.scheduled t k l j) ∧ (∀ k l, 0 ≤ x.1.prices.referrals k l) ∧
   ∀ z, dom x z → (1-d.gamma)*x.1.prices.base +
    (∑ t, ∑ k, ∑ l, ∑ j, x.1.prices.scheduled t k l j*md d x z t k l j) +
    (∑ k, ∑ l, x.1.prices.referrals k l*dy d z k l) ≤ imm x z) ∧
  (x.1.prices.base +
    (∑ t, ∑ k, ∑ l, ∑ j, refVal d t k j*x.1.prices.scheduled t k l j) +
    (∑ k, ∑ l, x.1.prices.referrals k l*arrival d k l) = net x) ∧
  dom x (d.observed,x.1.action) ∧ ∀ a, dom x (d.observed,a) → report d x x.1.action ≤ report d x a

theorem verbatim (d : Input p) (x : Data p) :
    ((submitted p).feasible d x ↔ rows (closure d x) d x) ∧
    (submitted p).value d x = (net x,report d x x.1.action) ∧ (submitted p).observe d x = x.1 :=
  by
  refine ⟨?_,rfl,rfl⟩
  unfold rows
  dsimp only [submitted]
  repeat' apply and_congr
  all_goals try exact Iff.rfl
  · refine forall_congr' fun t => forall_congr' fun k => forall_congr' fun j => ?_
    apply imp_congr_right
    intro e
    have nz : j.val ≠ 0 := by omega
    simp only [tail, if_neg nz, zero_add]
    <;> exact Iff.rfl
  · refine forall_congr' fun s => forall_congr' fun a => forall_congr' fun t =>
      forall_congr' fun k => forall_congr' fun l => forall_congr' fun j => ?_
    by_cases z : j.val = 0
    · have bad : ¬ j.val ≥ 1 := by omega
      simp only [future, bad, false_and, if_false]
      <;> exact Iff.rfl
    · simp only [future, tail, shiftDay, if_neg z, Nat.succ_ne_zero, if_false, zero_add]
      <;> exact Iff.rfl
  · refine forall_congr' fun s => forall_congr' fun a => forall_congr' fun t =>
      forall_congr' fun k => forall_congr' fun l => forall_congr' fun j => ?_
    by_cases z : j.val = 0
    · have bad : ¬ j.val ≥ 1 := by omega
      simp only [bad, false_and, if_false]
      <;> exact Iff.rfl
    · simp only [tail, shiftDay, if_neg z, Nat.succ_ne_zero, if_false, zero_add]
      <;> exact Iff.rfl

theorem busyEq (s : State p) (a : Action p) (k : K p) (l : L p) :
    busy s a k l = (today s a k l:ℝ) := by simp [today,busy]
theorem agencyEq (d : Input p) (s : State p) (a : Action p) :
    agency d s a ↔ actOK d s a := by
  have hs : (∑ k, ∑ l, d.service k*((today s a k l:ℝ) - (a.divert k l:ℝ))) =
      (∑ k, (∑ l, ((today s a k l:ℝ)-(a.divert k l:ℝ)))*d.service k) := by
    exact Finset.sum_congr rfl (fun k _ => by rw [mul_comm,Finset.mul_sum])
  unfold agency actOK
  simp only [busyEq,hs,and_assoc]
  apply and_congr
  · apply forall_congr'
    intro k
    apply forall_congr'
    intro l
    rw [← Nat.cast_sum,← Nat.cast_add,Nat.cast_inj,Nat.cast_le,Nat.cast_le]
    constructor
    · rintro ⟨he,_,ha,hd⟩
      refine ⟨he,fun t ht => ?_,hd⟩
      simpa only [if_neg (not_le.mpr ht)] using ha t
    · rintro ⟨he,ha,hd⟩
      refine ⟨he,he ▸ Nat.le_add_right _ _,?_,hd⟩
      intro t
      split_ifs with ht
      · rw [← he]
        exact (Finset.single_le_sum (f:=fun u => a.assign u k l) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ t)).trans (Nat.le_add_left _ _)
      · exact ha t (lt_of_not_ge ht)
  · apply and_congr
    · apply forall_congr'
      intro l
      exact and_congr Iff.rfl and_left_comm
    · apply and_congr Iff.rfl
      exact and_congr Iff.rfl (by
        constructor
        · rintro ⟨he,ha,hb,hc,hd⟩
          exact ⟨ha,hc,hd,he,hb⟩
        · rintro ⟨ha,hc,hd,he,hb⟩
          exact ⟨he,ha,hb,hc,hd⟩)

theorem futureEq (d : Input p) (s : State p) (a : Action p) (t : T p) (k : K p) (l : L p) (j : J p k) :
    future d s a t k l j = nextX d s a t k l j := by
  have h : j.val ≥ 1 ↔ j.val ≠ 0 := by omega
  unfold future nextX
  simp only [h]
  split
  · rename_i he
    let u : J p k := ⟨j.val-1,by omega⟩
    have hu : u.val + 1 = j.val := by dsimp [u];omega
    unfold trials
    rw [Finset.sum_eq_single u,if_pos hu,← mul_div_assoc]
    · simp [u,apply_ite Nat.cast]
    · intro r _ hn
      exact if_neg (fun hr => hn (Fin.ext (by omega)))
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  · unfold shiftDay
    by_cases ht : t.val+1 < p.lastDay+1
    · let u : T p := ⟨t.val+1,ht⟩
      rw [Finset.sum_eq_single u]
      · simp [u,ht]
      · intro r _ hn
        exact if_neg (fun hr => hn (Fin.ext hr))
      · exact fun hn => (hn (Finset.mem_univ _)).elim
    · rw [dif_neg ht]
      apply Finset.sum_eq_zero
      intro u _
      exact if_neg (fun he : u.val = t.val+1 => ht (he ▸ u.isLt))
theorem chargeEq (d : Input p) (a : Action p) : charge d a = immediate d a := by
  unfold charge immediate
  rw [add_right_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  simp only [Nat.cast_add,Nat.cast_one]
  ring


-- The manuscript places weights in ℓ¹₊(G) (sum_convention), with absolutely
-- convergent charges and moments. The zero extension fixes the ambient type.
def wellFormed (d : Input p) (x : Data p) :=
  (∀ z, x.1.weights z ≠ 0 → dom x z) ∧ Summable x.1.weights ∧
  Summable (fun z => x.1.weights z*immediate d z.2) ∧
  (∀ t k l j, Summable (fun z => x.1.weights z*dx d z t k l j)) ∧
  (∀ k l, Summable (fun z => x.1.weights z*dy d z k l))
def raw (d : Input p) (x : Data p) := rows True d x ∧ wellFormed d x
theorem frozen (d : Input p) (x : Data p) :
    (submitted p).feasible d x ∧ wellFormed d x ↔ raw d x ∧ closure d x := by
  rw [(verbatim d x).1]
  unfold raw rows
  simp only [true_and]
  tauto

structure Links (d : Input p) (x : Data p) : Prop where
  domain : ∀ z, dom x z ↔ member d z
  time : ∀ z, dom x z → ∀ t k l (j : J p k), fut x z t k l j.val = nextX d z.1 z.2 t k l j
  cost : ∀ z, dom x z → imm x z = immediate d z.2
  support : ∀ z, x.1.weights z ≠ 0 → dom x z
theorem links {d : Input p} {x : Data p} (hx : raw d x) : Links d x := by
  obtain ⟨⟨_,h1,_,h2,_,h3,_⟩,hs⟩ := hx
  refine ⟨?_,?_,?_,hs.1⟩
  · rintro ⟨s,a⟩
    rw [h1,agencyEq]
  · rintro ⟨s,a⟩ hz t k l j
    exact (h2 s a t k l j hz).trans (futureEq _ _ _ _ _ _ _)
  · rintro ⟨s,a⟩ hz
    exact (h3 s a hz).trans (chargeEq d a)
theorem Links.tsum {d : Input p} {x : Data p} (h : Links d x) (f g : Pair p → ℝ)
    (eq : ∀ z, dom x z → f z = g z) :
    (∑' z, if dom x z then x.1.weights z*f z else 0) = ∑' z, x.1.weights z*g z := by
  apply tsum_congr
  intro z
  by_cases hz : dom x z
  · rw [if_pos hz,eq z hz]
  · rw [if_neg hz,not_ne_iff.mp (mt (h.support z) hz),zero_mul]
theorem Links.total {d : Input p} {x : Data p} (h : Links d x) :
    (∑' z, if dom x z then x.1.weights z*1 else 0) = ∑' z, x.1.weights z := by
  simpa using h.tsum (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)
theorem Links.netEq {d : Input p} {x : Data p} (h : Links d x) :
    net x = calibration d x.1.weights := h.tsum _ _ h.cost
theorem Links.mdEq {d : Input p} {x : Data p} (h : Links d x) {z : Pair p} (hz : dom x z)
    (t : T p) (k : K p) (l : L p) (j : J p k) :
    md d x z t k l j = dx d z t k l j := by rw [md,h.time z hz t k l j];rfl
theorem Links.patients {d : Input p} {x : Data p} (h : Links d x)
    (t : T p) (k : K p) (l : L p) (j : J p k) :
    (∑' z, if dom x z then x.1.weights z*md d x z t k l j else 0) =
    ∑' z, x.1.weights z*dx d z t k l j := h.tsum _ _ (fun _ hz => h.mdEq hz t k l j)
theorem Links.referrals {d : Input p} {x : Data p} (h : Links d x) (k : K p) (l : L p) :
    (∑' z, if dom x z then x.1.weights z*dy d z k l else 0) =
    ∑' z, x.1.weights z*dy d z k l := h.tsum _ _ (fun _ _ => rfl)
theorem Links.day {d : Input p} {x : Data p} (h : Links d x) {a : Action p}
    (ha : dom x (d.observed,a)) :
    report d x a = score d x.1.prices a := by
  simp only [report,score,h.cost _ ha,h.time _ ha]
theorem refEq (d : Input p) (t : T p) (k : K p) (j : J p k) :
    refVal d t k j = target d t k j := by
  unfold refVal target zeroRow
  split_ifs <;> first | rfl | contradiction | omega
theorem dualVal (d : Input p) (v : Prices p) :
    v.base + (∑ t, ∑ k, ∑ l, ∑ j, refVal d t k j*v.scheduled t k l j) +
    (∑ k, ∑ l, v.referrals k l*arrival d k l) = dualScore d v := by
  simp only [refEq,dualScore,mul_comm (target d _ _ _)]

theorem accepted {d : Input p} {x : Data p} (hx : raw d x) :
    (gold p).feasible d x.1 ∧ (submitted p).value d x = (gold p).value d x.1 := by
  have h := links hx
  obtain ⟨⟨ho,_,_,_,_,_,⟨_,hp,hm⟩,ha,hb,⟨hu,hv,hw⟩,he,h0,h1⟩,hs⟩ := hx
  have bw : weightsOK d x.1.weights := by
    refine ⟨?_,hs.2.1,hs.2.2.1,?_,?_,?_⟩
    · intro z
      refine ⟨?_,fun hz => (h.domain z).mp (h.support _ hz)⟩
      by_cases hz : x.1.weights z = 0
      · exact hz.ge
      · exact hp _ (h.support _ hz)
    · rwa [h.total] at hm
    · intro t k l j
      refine ⟨hs.2.2.2.1 t k l j,?_⟩
      simpa only [h.patients,refEq] using ha t k l j
    · intro k l
      exact ⟨hs.2.2.2.2 k l,by simpa only [h.referrals] using hb k l⟩
  have pv : pricesOK d x.1.prices := by
    refine ⟨hu,hv,?_⟩
    intro s a hg hh
    have hz := (h.domain (s,a)).mpr ⟨hg,hh⟩
    simpa only [h.cost _ hz,h.mdEq hz] using hw _ hz
  rw [dualVal,h.netEq] at he
  refine ⟨⟨bw,fun _ h' => he ▸ weak h' pv,pv,fun _ h' => (weak bw h').trans he.ge,
    ((h.domain _).mp h0).2,?_⟩,?_⟩
  · intro a ha
    have hz := (h.domain (d.observed,a)).mpr ⟨ho,ha⟩
    simpa only [h.day h0,h.day hz] using h1 a hz
  · rw [(verbatim d x).2.1,h.netEq,h.day h0];rfl


def encode (d : Input p) (b : Result p) : Data p :=
  (b,member d,fun z t k l j => if hj : j < p.lastVisit k+1 then nextX d z.1 z.2 t k l ⟨j,hj⟩ else 0,
    fun z => immediate d z.2)
theorem encodeLinks {d : Input p} {b : Result p} (hb : weightsOK d b.weights) :
    Links d (encode d b) := by
  refine ⟨fun _ => Iff.rfl,?_,fun _ _ => rfl,fun z hz => (hb.1 z).2 hz⟩
  intro z _ t k l j
  simp only [fut,encode,dif_pos j.isLt]
theorem complete {d : Input p} (hd : (gold p).accepts d) {b : Result p} (hb : (gold p).feasible d b) :
    raw d (encode d b) := by
  obtain ⟨bw,hmin,pv,hmax,ha,hbest⟩ := hb
  have h := encodeLinks bw
  have ho := hd.1
  have h0 : dom (encode d b) (d.observed,b.action) := ⟨ho,ha⟩
  refine ⟨⟨ho,?_,?_,?_,trivial,?_,⟨gammaLt bw,fun z _ => (bw.1 z).1,?_⟩,?_,?_,
    ⟨pv.1,pv.2.1,?_⟩,?_,h0,?_⟩,h.support,bw.2.1,bw.2.2.1,
    fun t k l j => (bw.2.2.2.2.1 t k l j).1,fun k l => (bw.2.2.2.2.2 k l).1⟩
  · intro s a
    rw [agencyEq] <;> rfl
  · intro t k j hj
    exact (hd.2.2.2.2.2.2.2.2 k).2.2.2.2.2.2.1 j (by omega)
  · intro s a t k l j hz
    rw [h.time _ hz,futureEq]
  · intro s a hz
    rw [h.cost _ hz,chargeEq]
  · rw [h.total];exact bw.2.2.2.1
  · intro t k l j
    rw [h.patients,refEq];exact (bw.2.2.2.2.1 t k l j).2
  · intro k l
    rw [h.referrals];exact (bw.2.2.2.2.2 k l).2
  · intro z hz
    simp only [h.cost _ hz,h.mdEq hz]
    exact pv.2.2 z.1 z.2 hz.1 hz.2
  · rw [dualVal,h.netEq];exact strong bw pv hmin hmax
  · intro a hz
    change report d (encode d b) b.action ≤ _
    rw [h.day h0,h.day hz];exact hbest a hz.2

end Care
open Care
theorem effective {p : GParam} (d : Input p) (hd : (gold p).accepts d)
    (b : Result p) (z : ℝ × ℝ) :
    (∃ x : Data p, raw d x ∧ (submitted p).observe d x = b ∧ (submitted p).value d x = z) ↔
    (gold p).feasible d b ∧ (gold p).value d b = z := by
  constructor
  · rintro ⟨x,hx,rfl,hz⟩
    obtain ⟨hf,he⟩ := accepted hx
    exact ⟨hf,he.symm.trans hz⟩
  · rintro ⟨hb,rfl⟩
    have hx := complete hd hb
    exact ⟨encode d b,hx,rfl,(accepted hx).2⟩
end
#print axioms effective
#print axioms Care.strong
#print axioms Care.frozen

#check effective

#check effective
#check Care.strong
#check Care.frozen


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace CareModes
open Classical PlanGraph
open scoped BigOperators
open Care CompleteCareAction
def candidate (p : GParam) (live : Bool) :=
  {submitted p with feasible := fun d x => raw d x ∧ (live = true → closure d x)}
def reference (p : GParam) (live : Bool) :=
  {gold p with feasible := fun d b => (gold p).feasible d b ∧
    (live = true → closure d (encode d b))}
theorem exactDomain {p : GParam} {d : Input p} {x : Data p} (h : raw d x) :
    closure d x ↔ closure d (encode d x.1) := by
  have eq : dom x = member d := funext fun z => propext ((links h).domain z)
  unfold Care.closure
  rw [eq]
  rfl
theorem result (p : GParam) (live : Bool) :
    Equivalent (reference p live) (candidate p live) ∧
    (∀ d (x : Data p), (candidate p true).feasible d x ↔
      (submitted p).feasible d x ∧ wellFormed d x) := by
  refine ⟨?_,fun d x => ?_⟩
  · apply equivalentOfTransfers
    · rfl
    · intro d hd b h
      have hx := complete hd h.1
      exact ⟨encode d b,⟨hx,fun e => (exactDomain hx).mpr (h.2 e)⟩,rfl,(Care.accepted hx).2⟩
    · intro d _ x h
      have hx := Care.accepted h.1
      exact ⟨x.1,⟨hx.1,fun e => (exactDomain h.1).mp (h.2 e)⟩,rfl,hx.2.symm⟩
  · rw [frozen]
    exact and_congr Iff.rfl ⟨fun f => f rfl,fun f _ => f⟩
end CareModes
end
#check CareModes.result
#print axioms CareModes.result

namespace CareSeparation

-- status: counter
-- scope: 一天一个病种、一区域。新转诊量为零或二各半，均值一，状态上界一。参考按均值校准可行，冻结提交额外逐支持点限制，排除该实例。若题目要求状态上界覆盖全部到达则属于输入边界差异。
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open CompleteCareAction
open scoped BigOperators
noncomputable section
open Care Classical
attribute [local instance] Classical.propDecidable
abbrev par : Parameter := ⟨1,1,0,fun _=>0⟩
def mass (n : ℕ) : ℝ := (if n=0 then 1/2 else 0)+(if n=2 then 1/2 else 0)
def state : State par := ⟨fun _ _ _ _=>0,fun _ _=>1⟩
def act : Action par := ⟨fun _ _=>1,fun _ _=>0,fun _ _ _=>0,fun _ _=>false,fun _=>false,fun _=>0,0,0,0⟩
def dX : Input par := ⟨fun _=>1,fun _=>1,fun _ _ _ _=>0,fun _ _=>1,state,fun _=>1,fun _=>1/2,fun _ _=>1/2,
    fun _ _=>mass,fun _ _=>0,1,0,4,0,0,0,0,0,0⟩
def vals : Prices par := ⟨0,fun _ _ _ _=>0,fun _ _=>0⟩
def weight (z : Pair par) : ℝ := if z=(state,act) then 1 else 0
def result : Result par := ⟨weight,vals,act⟩
theorem mid : HasSum mass 1 := by
  convert (hasSum_ite_eq (0:ℕ) ((1:ℝ)/2)).add (hasSum_ite_eq (2:ℕ) ((1:ℝ)/2)) using 1
  norm_num
theorem means : HasSum (fun n : ℕ => (n:ℝ)*mass n) 1 := by
  convert hasSum_ite_eq (2:ℕ) (1:ℝ) using 1
  funext n
  by_cases h : n=0
  · subst n; norm_num [mass]
  · by_cases e : n=2
    · subst n;norm_num [mass]
    · simp [mass,e,h]
theorem stock : stockOK dX state := by simp [stockOK,state,dX]
theorem action : actOK dX state act := by
  norm_num [actOK,dX,state,act,today,bit]
theorem accepted : (gold par).accepts dX := by
  refine ⟨stock,by decide,by decide,by norm_num[dX],by norm_num[dX],le_rfl,
    fun _ _ => le_rfl,⟨0,rfl⟩,fun k => ⟨Nat.zero_lt_one,le_rfl,Nat.zero_lt_one,le_rfl,zero_le_one,?_,?_,?_⟩⟩
  · norm_num [lawOK,dX,J,Fin.sum_univ_one]
  · intro j e
    exact False.elim (e (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)))
  · intro l
    refine ⟨by norm_num[dX],?_,mid.summable,mid.tsum_eq,means.summable⟩
    intro n;change 0≤mass n
    unfold mass;split_ifs <;> norm_num
theorem atomSum (f : Pair par → ℝ) : HasSum (fun z => weight z * f z) (f (state,act)) := by
  convert hasSum_ite_eq (state,act) (f (state,act)) using 1
  funext z;by_cases e : z=(state,act) <;> simp [weight,e]
theorem weights : weightsOK dX weight := by
  have h : HasSum weight 1 := hasSum_ite_eq _ _
  refine ⟨?_,h.summable,(atomSum _).summable,?_,?_,?_⟩
  · intro z
    by_cases e : z=(state,act)
    · subst z;exact ⟨by simp [weight],fun _=>⟨stock,action⟩⟩
    · simp [weight,e]
  · norm_num [h.tsum_eq,dX]
  · intro t k l j
    have q := atomSum (fun z=>dx dX z t k l j)
    refine ⟨q.summable,?_⟩
    rw [q.tsum_eq];simp [target,dx,state,dX]
  · intro k l
    have q := atomSum (fun z=>dy dX z k l)
    refine ⟨q.summable,?_⟩
    rw [q.tsum_eq]
    have a : arrival dX k l=1 := means.tsum_eq
    rw [a]
    simp [dy,state,dX]
theorem price : pricesOK dX vals := by simp [pricesOK,dX,vals,immediate]
theorem yes : (gold par).feasible dX result := by
  have eq : calibration dX weight = dualScore dX vals := by simp [calibration,immediate,dX,dualScore,vals]
  refine ⟨weights,fun b h => eq.le.trans (weak h price),price,
    fun v h => (weak weights h).trans eq.le,action,?_⟩
  intro a _
  simp [score,result,immediate,dX]
theorem mismatch : ¬∀ p:GParam,PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro e
  obtain ⟨x,hx,_,_⟩ := ((e par).2 dX accepted result _).mp ⟨_,yes,rfl,rfl⟩
  have c := ((verbatim dX x).1.mp hx).2.2.2.2.1.1 0 0 2 (by norm_num [dX,mass])
  norm_num [dX] at c
theorem mismatchseparation :
    (WholeReference.model par).accepts dX ∧
    (∃ y, (WholeReference.model par).feasible dX y) ∧
    ¬ (∃ x, (submitted par).feasible dX x) := by
  refine ⟨accepted,⟨result,yes⟩,?_⟩
  rintro ⟨x,hx⟩
  have c := ((verbatim dX x).1.mp hx).2.2.2.2.1.1 0 0 2 (by norm_num [dX,mass])
  norm_num [dX] at c
end
#print axioms mismatch
#check mismatch
#print axioms mismatchseparation
#check mismatchseparation


end CareSeparation
