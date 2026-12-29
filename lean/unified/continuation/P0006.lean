import Submission
import PlanGraph
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open WholeReference
open scoped BigOperators
noncomputable section

def b (x : Bool) : ℝ := if x then 1 else 0
def n (x : Bool) : Nat := if x then 1 else 0
theorem count {m : Nat} (x : Fin m → Bool) : (∑ i, b (x i)) = 1 ↔ (∑ i, n (x i)) = 1 := by
  rw [← Nat.cast_inj (R:=ℝ)]
  simp [b,n,Nat.cast_sum]

theorem one {m : Nat} {x : Fin m → Bool} (h : (∑ i, n (x i)) = 1) :
    ∃! i, x i = true := by
  simp only [n,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
  have hs (k) : x k = true ↔ k = i := by
    simpa using (show k ∈ Finset.univ.filter (fun l => x l = true) ↔ k ∈ ({i}:Finset (Fin m)) by rw [hi])
  exact ⟨i,(hs i).mpr rfl,fun k hk => (hs k).mp hk⟩

theorem weighted {m : Nat} {x : Fin m → Bool} (h : (∑ i, n (x i)) = 1)
    (c : Fin m → ℝ) (k : Fin m) (hk : x k = true) :
    (∑ i, c i * b (x i)) = c k := by
  obtain ⟨i,_,hi⟩ := one h
  rw [Finset.sum_eq_single k]
  · simp [b,hk]
  · intro j _ hj
    have hn : ¬ x j = true := fun he => hj ((hi j he).trans (hi k hk).symm)
    simp [b,hn]
  · simp

theorem allbit {m : Nat} (x : Fin m → Bool) (h : (m:ℝ) ≤ ∑ i, b (x i)) :
    ∀ i, x i = true := by
  intro i
  have hz : ∑ k, (1-b (x k)) ≤ 0 := by
    rw [Finset.sum_sub_distrib, sub_nonpos]; simpa using h
  have hb : 1-b (x i) ≤ 0 :=
    (Finset.single_le_sum (f:=fun k => 1-b (x k))
      (fun k _ => by cases hk : x k <;> simp [b,hk]) (Finset.mem_univ i)).trans hz
  cases he : x i <;> simp [b,he] at hb ⊢
  exact not_le.mpr zero_lt_one hb

theorem mc (v a u : ℝ) (z : Bool) :
    (0 ≤ v ∧ v ≤ a ∧ v ≤ u * b z ∧ a-u*(1-b z) ≤ v) ↔
    (0 ≤ v ∧ v ≤ a ∧ v ≤ (if z then u else 0) ∧ v ≥ a-(if z then 0 else u)) := by
  cases z <;> simp [b,ge_iff_le]

theorem agree (p : Parameter) (d : Input p) (x : Plan p) (hd : (model p).accepts d) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [submitted,div_one]
  constructor
  · rintro ⟨phys,hmc⟩
    obtain ⟨cap,lev,dist,matchD,inv⟩ := phys
    have hl i f := (count (x.level i f)).mp (lev i f).1
    have req (i : I p) (j : D i) (hj : x.distribution i j = true) :
        ∀ f, x.level i f (d.required i f j) = true := by
      apply allbit (fun f => x.level i f (d.required i f j))
      have h := matchD i j
      rw [hj] at h
      change (p.facilities:ℝ)*1 ≤ _ at h
      rwa [mul_one] at h
    have mf i j s := (mc (x.paidFull i j s) _ _ (x.distribution i j)).mp (hmc i j s).1
    have md i j s := (mc (x.paidDiscount i j s) _ _ (x.distribution i j)).mp (hmc i j s).2
    refine ⟨hl,fun i f => (lev i f).2.1,?_,?_,cap,fun i => (count _).mp (dist i),?_,?_,?_,
      fun i j s => (inv i j s).2.1,fun i j s => (inv i j s).2.2.1.symm,
      hd.2 x ⟨cap,lev,dist,matchD,inv⟩,fun i j s => (mf i j s).2.1,fun i j s => (mf i j s).2.2.1,
      fun i j s => (mf i j s).2.2.2,fun i j s => (md i j s).2.1,
      fun i j s => (md i j s).2.2.1,fun i j s => (md i j s).2.2.2⟩
    · intro i f k hk
      rw [← weighted (hl i f) (d.lower i f) k hk]
      exact (lev i f).2.2.1
    · intro i f k hk
      rw [min_comm,← weighted (hl i f) (fun l => min (d.facilityBound f) (d.upper i f l)) k hk]
      exact (lev i f).2.2.2
    · intro i f j k he
      obtain ⟨l,_,hl'⟩ := one (hl i f)
      exact (hl' _ (req i j he.1 f)).trans (hl' _ he.2).symm
    · intro i j s
      rw [(inv i j s).1]
      exact Finset.sum_congr rfl (fun f _ => mul_comm _ _)
    · intro i j s
      obtain ⟨hf,hd',hi⟩ := (inv i j s).2.2.2
      exact ⟨hi,hf,hd',(mf i j s).1,(md i j s).1⟩
  · rintro ⟨lev,np,lb,ub,cap,dist,req,inv,pos,hf,hi,_,a,bf,c,e,f,g⟩
    refine ⟨⟨cap,?_,fun i => (count _).mpr (dist i),?_,?_⟩,?_⟩
    · intro i f
      refine ⟨(count _).mpr (lev i f),np i f,?_⟩
      obtain ⟨k,hk,_⟩ := one (lev i f)
      constructor
      · exact (weighted (lev i f) (d.lower i f) k hk).le.trans (lb i f k hk)
      · have hu := ub i f k hk
        rw [min_comm] at hu
        exact hu.trans (weighted (lev i f)
          (fun l => min (d.facilityBound f) (d.upper i f l)) k hk).ge
    · intro i j
      change (p.facilities:ℝ)*b (x.distribution i j) ≤ ∑ f,b (x.level i f (d.required i f j))
      cases he : x.distribution i j
      · simp only [b,Bool.false_eq_true,if_false,mul_zero]
        exact Finset.sum_nonneg (fun f _ => by split <;> simp)
      · have h (f : F p) : x.level i f (d.required i f j) = true := by
          obtain ⟨l,hl,_⟩ := one (lev i f)
          rw [req i f j l ⟨he,hl⟩]
          exact hl
        simp [h,b,F]
    · intro i j s
      refine ⟨?_,hf i j s,(hi i j s).symm,(pos i j s).2.1,(pos i j s).2.2.1,(pos i j s).1⟩
      rw [inv]
      exact Finset.sum_congr rfl (fun f _ => mul_comm _ _)
    · intro i j s
      exact ⟨(mc _ _ _ (x.distribution i j)).mpr ⟨(pos i j s).2.2.2.1,a i j s,bf i j s,c i j s⟩,
        (mc _ _ _ (x.distribution i j)).mpr ⟨(pos i j s).2.2.2.2,e i j s,f i j s,g i j s⟩⟩

theorem values (p : Parameter) (d : Input p) (x : Plan p) :
    (model p).value d x = (submitted p).value d x := by
  simp only [model,submitted,sub_eq_add_neg]
  exact add_comm _ _


theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := WholeReference.model p)
    (b := submitted p) rfl ?_ ?_
  · intro d hd x h
    exact ⟨x,(agree p d x hd).mp h,rfl,(values p d x).symm⟩
  · intro d hd x h
    exact ⟨x,(agree p d x hd).mpr h,rfl,values p d x⟩

#print axioms verified
