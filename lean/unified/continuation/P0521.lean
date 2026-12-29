import Submission
import PlanGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Lattice
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Risk
open WholeReference
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 13000

open Classical
attribute [local instance] Classical.propDecidable
section Distribution
variable {n : ℕ} (w c : Fin n → ℝ) (α : ℝ)
def F (t : ℝ) : ℝ := ∑ i, if c i ≤ t then w i else 0
def leftF (t : ℝ) : ℝ := ∑ i, if c i < t then w i else 0
def var : ℝ := sInf {t | F w c t ≥ α}
def tail (t : ℝ) : ℝ := ∑ i, w i * max (c i - t) 0
def score (t : ℝ) : ℝ := t + 1/(1-α) * tail w c t
def optimum (g : ℝ → ℝ) : ℝ := sInf {z | ∃ t, z = g t}

lemma roundDown (pos : 0 < α) (test : Fin n → Prop) [DecidablePred test]
    (ht : α ≤ ∑ i, if test i then w i else 0)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ i, test i ∧ α ≤ F w c (c i) := by
  let s := Finset.univ.filter test
  have hs : s.Nonempty := by
    by_contra h
    have e : ∀ i, ¬ test i := fun i hi => h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    simp [e] at ht
    exact pos.not_le ht
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image s c hs
  refine ⟨i,(Finset.mem_filter.mp hi).2,ht.trans ?_⟩
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : test j
  · rw [if_pos hj,if_pos (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩))]
  · rw [if_neg hj]
    split
    · exact hw _
    · exact le_rfl
lemma var_bounds (pos : 0 < α) (upper : α < 1) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i,w i = 1) :
    α ≤ F w c (var w c α) ∧ leftF w c (var w c α) ≤ α := by
  let s := Finset.univ.filter fun i => α ≤ F w c (c i)
  have hs : s.Nonempty := by
    obtain ⟨i,_,hi⟩ := roundDown w c α pos (fun _ => True) (by simpa [mass] using upper.le) hw
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image s c hs
  have least : IsLeast {t | F w c t ≥ α} (c i) := by
    refine ⟨(Finset.mem_filter.mp hi).2,?_⟩
    intro z hz
    obtain ⟨j,hj,h⟩ := roundDown w c α pos (fun j => c j ≤ z) hz hw
    exact (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).trans hj
  rw [show var w c α = c i from least.csInf_eq]
  refine ⟨least.1,le_of_not_gt ?_⟩
  intro h
  obtain ⟨j,hj,h'⟩ := roundDown w c α pos (fun j => c j < c i) h.le hw
  exact hj.not_le (hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))

lemma tail_le (hw : ∀ i, 0 ≤ w i) (mass : ∑ i,w i = 1)
    (t z : ℝ) (b : Fin n → Prop) [DecidablePred b]
    (lo : ∀ i, b i → c i ≤ z) (hi : ∀ i, ¬b i → z ≤ c i) :
    tail w c z - tail w c t ≤ (1 - ∑ i,if b i then w i else 0) * (t-z) := by
  rw [← mass,← Finset.sum_sub_distrib, Finset.sum_mul,tail,tail,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : b i
  · rw [if_pos h,sub_self,zero_mul,max_eq_right (sub_nonpos.mpr (lo i h)),mul_zero]
    exact sub_nonpos.mpr (mul_nonneg (hw i) (le_max_right _ _))
  · rw [if_neg h,sub_zero,max_eq_left (sub_nonneg.mpr (hi i h)),← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    linarith [le_max_left (c i-t) (0:ℝ)]
lemma optimal (pos : 0 < α) (upper : α < 1) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i,w i = 1)
    (t : ℝ) : score w c α (var w c α) ≤ score w c α t := by
  let z := var w c α
  obtain ⟨ho,hu⟩ := var_bounds w c α pos upper hw mass
  have bound : tail w c z - tail w c t ≤ (1-α)*(t-z) := by
    rcases le_total z t with h|h
    · apply (tail_le w c hw mass t z (fun i => c i ≤ z) (fun _ a => a) (fun _ a => (not_le.mp a).le)).trans
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left ho _) (sub_nonneg.mpr h)
    · apply (tail_le w c hw mass t z (fun i => c i < z) (fun _ a => a.le) (fun _ a => not_lt.mp a)).trans
      exact mul_le_mul_of_nonpos_right (sub_le_sub_left hu _) (sub_nonpos.mpr h)
  change z + 1/(1-α)*tail w c z ≤ t + 1/(1-α)*tail w c t
  have den := sub_pos.mpr upper
  field_simp
  apply div_le_div_of_nonneg_right _ den.le
  linarith

lemma tail_split (mass : ∑ i,w i = 1) (z : ℝ) :
    tail w c z = (∑ i, if c i > z then w i * c i else 0) - (1 - F w c z) * z := by
  rw [← mass,F,← Finset.sum_sub_distrib,Finset.sum_mul,← Finset.sum_sub_distrib,tail]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : c i ≤ z
  · rw [if_pos h,if_neg (not_lt.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [if_neg h,if_pos (not_le.mp h),max_eq_left (sub_nonneg.mpr (not_le.mp h).le)]
    ring
lemma attain (g : ℝ → ℝ) (a : ℝ) (h : ∀ b, g a ≤ g b) : optimum g = g a := by
  have hh : IsLeast {z | ∃ b, z = g b} (g a) := by
    refine ⟨⟨a,rfl⟩,?_⟩
    rintro z ⟨b,rfl⟩
    exact h b
  exact hh.csInf_eq
lemma formula (pos : 0 < α) (upper : α < 1) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i,w i = 1) :
    optimum (score w c α) =
      1/(1-α)*((∑ i, if c i > var w c α then w i*c i else 0) +
        (F w c (var w c α)-α)*var w c α) := by
  rw [attain _ _ (optimal w c α pos upper hw mass),score,tail_split w c mass]
  have den := sub_pos.mpr upper
  field_simp
  ring
end Distribution

abbrev N (p : Parameter) := Fin p.nNode
variable {p : Parameter} (d : Input p) (x : Plan p) (i : N p)
abbrev kid (j : N p) := j ≠ d.root ∧ d.parent j = i
abbrev terminal := ¬ ∃ j, kid d i j
abbrev branch := ¬ terminal d i ∧ d.probability i > 0
def prob (j : N p) := d.probability j / d.probability i
def wt (j : N p) := if kid d i j then prob d i j else 0
def conf := d.confidence (d.stage i + 1)
def weight := d.weight (d.stage i + 1)
def cost :=
  (∑ a, d.maintain (d.stage i) a * ∑ j, if d.ancestor j i then (x.acquire j a:ℝ) else 0) +
  (∑ a, ∑ b, d.service (d.stage i) a b * x.allocate i a b)
def dist (t : ℝ) := ∑ j, if kid d i j then if cost d x j ≤ t then prob d i j else 0 else 0
def quant := sInf {t | dist d x i t ≥ conf d i}
def conditional (t : ℝ) :=
  t + 1/(1-conf d i) * (∑ j, if kid d i j then prob d i j*max (cost d x j - t) 0 else 0)
def aggregate (t : ℝ) :=
  d.probability i*weight d i*t +
  ∑ j, if kid d i j then d.probability j*(d.weight (d.stage j)/(1-d.confidence (d.stage j)))*
    max (cost d x j-t) 0 else 0
def blend :=
  (1-weight d i)*(∑ j,if kid d i j then prob d i j*cost d x j else 0) +
  weight d i*optimum (conditional d x i)
def full := cost d x d.root +
  ∑ j, if branch d j then d.probability j * blend d x j else 0
def obj :=
  ∑ j, d.probability j * ((if j = d.root then cost d x j else (1-d.weight (d.stage j))*cost d x j) +
    ((if terminal d j then 0 else weight d j*x.threshold j) +
    if j = d.root then 0 else d.weight (d.stage j)/(1-d.confidence (d.stage j))*x.excess j))

lemma stages (hd : (model p).accepts d) : 1 ≤ d.stage i ∧ d.stage i ≤ d.stages ∧ 0 ≤ d.probability i ∧ d.probability i ≤ 1 :=
  hd.2.2.2.2.2.1 i
lemma depth (hd : (model p).accepts d) {j} (h : kid d i j) : d.stage j = d.stage i + 1 := by
  rw [← hd.2.2.2.2.2.2.1 j h.1,h.2]
lemma hasChildren (hd : (model p).accepts d) (h : d.stage i < d.stages) :
    (∃ j, kid d i j) ∧ (∑ j, if kid d i j then d.probability j else 0) = d.probability i :=
  hd.2.2.2.2.2.2.2.2.1 i h
lemma leaf (hd : (model p).accepts d) : terminal d i ↔ d.stage i = d.stages := by
  constructor
  · intro h
    exact le_antisymm (stages d i hd).2.1 (le_of_not_gt fun hl => h (hasChildren d i hd hl).1)
  · rintro h ⟨j,hj⟩
    have hs := (stages d j hd).2.1
    rw [depth d i hd hj,h] at hs
    omega
lemma below (hd : (model p).accepts d) (h : ¬terminal d i) : d.stage i < d.stages :=
  lt_of_le_of_ne (stages d i hd).2.1 (fun e => h ((leaf d i hd).mpr e))
lemma parameters (hd : (model p).accepts d) (h : ¬terminal d i) : 0 ≤ weight d i ∧ weight d i ≤ 1 ∧
    0 < conf d i ∧ conf d i < 1 := by
  obtain ⟨j,hj⟩ := (hasChildren d i hd (below d i hd h)).1
  have ha := hd.2.2.2.2.2.2.2.2.2.2.2.2.2 j hj.1
  rw [depth d i hd hj] at ha
  exact ha
lemma positive (hd : (model p).accepts d) (h : branch d i) (j : N p) : 0 ≤ wt d i j := by
  unfold wt
  split
  · exact div_nonneg (stages d j hd).2.2.1 h.2.le
  · exact le_rfl
lemma mass (hd : (model p).accepts d) (h : branch d i) : ∑ j, wt d i j = 1 := by
  have hs := (hasChildren d i hd (below d i hd h.1)).2
  have he := congrArg (fun a => a / d.probability i) hs
  simp only [Finset.sum_div,div_self h.2.ne'] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro j _
  unfold wt prob
  split
  · rfl
  · rw [zero_div]

lemma scoreEq : conditional d x i = score (wt d i) (cost d x) (conf d i) := by
  funext t
  simp only [conditional,score,tail,wt,ite_mul,zero_mul]
lemma distEq : dist d x i = F (wt d i) (cost d x) := by
  funext t
  unfold dist F wt
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : kid d i j
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h,ite_self]
lemma scaled (hd : (model p).accepts d) (h : branch d i) (t : ℝ) :
    aggregate d x i t = d.probability i*weight d i*score (wt d i) (cost d x) (conf d i) t := by
  rw [aggregate,score,mul_add,tail,Finset.mul_sum,Finset.mul_sum]
  apply congrArg (fun a => d.probability i*weight d i*t + a)
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : kid d i j
  · rw [if_pos hj,wt,if_pos hj,depth d i hd hj,prob,weight,conf]
    have hpi := h.2.ne'
    have hcf := (sub_pos.mpr (parameters d i hd h.1).2.2.2).ne'
    unfold conf at hcf
    field_simp
    ring
  · rw [if_neg hj,wt,if_neg hj]; simp

def checks :=
  optimum (conditional d x i) =
    1/(1-conf d i)*((∑ j,if kid d i j then
      (if cost d x j > quant d x i then prob d i j*cost d x j else 0) else 0)
      + (dist d x i (quant d x i) - conf d i)*quant d x i) ∧
  optimum (aggregate d x i) = d.probability i * weight d i * optimum (conditional d x i) ∧
  (weight d i = 1 → blend d x i = optimum (conditional d x i)) ∧
  ∃ t, aggregate d x i t = optimum (aggregate d x i)
lemma risk (hd : (model p).accepts d) (h : branch d i) : checks d x i := by
  obtain ⟨hw,_,ha,hb⟩ := parameters d i hd h.1
  have pos := positive d i hd h
  have sum := mass d i hd h
  let z := var (wt d i) (cost d x) (conf d i)
  have q : quant d x i = z := by
    rw [quant,distEq]
    rfl
  have oo := optimal (wt d i) (cost d x) (conf d i) ha hb pos sum
  have minAux (t : ℝ) : aggregate d x i z ≤ aggregate d x i t := by
    rw [scaled d x i hd h,scaled d x i hd h]
    exact mul_le_mul_of_nonneg_left (oo t) (mul_nonneg h.2.le hw)
  have att := attain _ _ minAux
  refine ⟨?_,?_,?_,z,att.symm⟩
  · rw [q,distEq,scoreEq,formula _ _ _ ha hb pos sum]
    apply congrArg (fun a => (1/(1-conf d i))*a)
    apply congrArg (fun a => a + (F (wt d i) (cost d x) z-conf d i)*z)
    apply Finset.sum_congr rfl
    intro j _
    unfold wt
    by_cases hj : kid d i j
    · rw [if_pos hj,if_pos hj]
      rfl
    · rw [if_neg hj,if_neg hj,zero_mul,ite_self]
  · rw [att,scaled d x i hd h,scoreEq,attain _ _ oo]
  · intro he
    simp [blend,he]

abbrev neutral := ∀ k : ℕ, k ≥ 2 ∧ k ≤ d.stages → d.weight k = 0
def expect := ∑ j,d.probability j*cost d x j
lemma childTotal (hd : (model p).accepts d) (hn : neutral d) :
    (if branch d i then d.probability i*blend d x i else 0) =
      ∑ j, if kid d i j then d.probability j*cost d x j else 0 := by
  by_cases h : branch d i
  · have hw : weight d i = 0 := hn _ ⟨by have := (stages d i hd).1; omega,below d i hd h.1⟩
    rw [if_pos h,blend,hw,sub_zero,one_mul,zero_mul,add_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : kid d i j
    · rw [if_pos hj,if_pos hj,prob,← mul_assoc,mul_div_cancel₀ _ h.2.ne']
    · rw [if_neg hj,if_neg hj,mul_zero]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : kid d i j
    · have hb : ¬terminal d i := fun he => he ⟨j,hj⟩
      have hp := le_of_not_gt fun hp => h ⟨hb,hp⟩
      have hs := (hasChildren d i hd (below d i hd hb)).2
      have he : (if kid d i j then d.probability j else 0) ≤ d.probability i := by
        rw [← hs]
        exact Finset.single_le_sum (f := fun k => if kid d i k then d.probability k else 0)
          (fun k _ => by dsimp only; split; exact (stages d k hd).2.2.1; exact le_rfl) (Finset.mem_univ j)
      rw [if_pos hj] at he
      rw [if_pos hj,le_antisymm (he.trans hp) (stages d j hd).2.2.1,zero_mul]
    · rw [if_neg hj]

lemma sumTree (hd : (model p).accepts d) (hn : neutral d) :
    full d x = expect d x := by
  have a : cost d x d.root = ∑ j, if j = d.root then d.probability j * cost d x j else 0 := by
    simp [hd.2.2.2.2.1]
  unfold full expect
  rw [a]
  have reorder :
      (∑ i, if branch d i then d.probability i * blend d x i else 0) =
      (∑ j, ∑ i, if kid d i j then d.probability j * cost d x j else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i _ => childTotal d x i hd hn)
  rw [reorder,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = d.root <;> simp [kid,hj]
lemma neutralCost (hd : (model p).accepts d) (hn : neutral d) : obj d x = expect d x := by
  unfold obj expect
  apply Finset.sum_congr rfl
  intro j _
  have h1 : (if terminal d j then (0:ℝ) else weight d j*x.threshold j) = 0 := by
    split
    · rfl
    next h =>
      have hw : weight d j = 0 := hn _ ⟨by have := (stages d j hd).1; omega,below d j hd h⟩
      rw [hw,zero_mul]
  rw [h1,zero_add]
  by_cases hr : j = d.root
  · rw [if_pos hr,if_pos hr,add_zero]
  · have he := hd.2.2.2.2.2.2.1 j hr
    have hw := hn (d.stage j) ⟨by have := (stages d (d.parent j) hd).1; omega,(stages d j hd).2.1⟩
    rw [if_neg hr,if_neg hr,hw,sub_zero,one_mul,zero_div,zero_mul,add_zero]

lemma onlyRoot (hd : (model p).accepts d) (hs : d.stages = 1) :
    obj d x = cost d x d.root ∧ full d x = cost d x d.root ∧ ∀ j, j = d.root := by
  have hn : neutral d := by intro k hk; omega
  have hj : ∀ j, j = d.root := by
    intro j
    by_contra h
    have he := hd.2.2.2.2.2.2.1 j h
    have := (stages d (d.parent j) hd).1
    have := (stages d j hd).2.1
    omega
  have ex : expect d x = cost d x d.root := by
    unfold expect
    rw [Finset.sum_eq_single_of_mem d.root (Finset.mem_univ _) (fun j _ h => False.elim (h (hj j))),
      hd.2.2.2.2.1,one_mul]
  exact ⟨(neutralCost d x hd hn).trans ex,(sumTree d x hd hn).trans ex,hj⟩

lemma capacity (hd : (model p).accepts d) (a : Fin p.nFacility) (z : ℝ) :
    (∑ b,x.allocate i a b) ≤ d.capacity (d.stage i) a * z ↔
    (∑ b,x.allocate i a b / d.capacity (d.stage i) a) ≤ z := by
  have cp := hd.2.2.2.2.2.2.2.2.2.2.2.2.1 i a
  rw [← Finset.sum_div,div_le_iff cp,mul_comm z]
theorem feq (hd : (model p).accepts d) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  constructor
  · rintro ⟨a,b,c,e,u,f⟩
    refine ⟨⟨a,fun i hi => (f i hi).1⟩,⟨fun i hi => e i ((leaf d i hd).mp hi),u⟩,
      b,fun i j => (capacity d x i hd j _).mp (c i j),fun i hi => (f i hi).2,?_⟩
    refine ⟨fun i hi => risk d x i hd hi,fun hn => ⟨sumTree d x hd hn,neutralCost d x hd hn⟩,
      onlyRoot d x hd⟩
  · rintro ⟨⟨a,g⟩,⟨e,u⟩,b,c,f,_⟩
    exact ⟨a,b,fun i j => (capacity d x i hd j _).mpr (c i j),
      fun i hi => e i ((leaf d i hd).mpr hi),u,fun i hi => ⟨g i hi,f i hi⟩⟩
theorem veq (hd : (model p).accepts d) :
    (model p).value d x = (submitted p).value d x := by
  change _ = obj d x
  simp only [obj,fun i => leaf d i hd,← add_assoc]
  rfl
end
end Risk
open Risk
theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d hd x v
  constructor
  · rintro ⟨y,hy,hx,hv⟩
    exact ⟨y,(feq d y hd).mp hy,hx,(veq d y hd).symm.trans hv⟩
  · rintro ⟨y,hy,hx,hv⟩
    have ok := (feq d y hd).mpr hy
    exact ⟨y,ok,hx,(veq d y hd).trans hv⟩
#print axioms verified
