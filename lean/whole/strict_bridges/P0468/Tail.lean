import QueueLaw
open DispatchQueue468 Filter Finset
open scoped BigOperators Topology
noncomputable section
namespace Exact468
set_option maxHeartbeats 1800000

lemma noExtra (n k : ℕ) (hk : n < k) : tail n k = 0 := by
  induction n generalizing k with
  | zero => simp [tail,hk.ne']
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [tail, ih k (by omega), ih (k+2) (by omega)]
      norm_num

lemma emptyTail (n : ℕ) : tail n 0 = 1 := by cases n <;> simp [tail]

lemma meanStep (n : ℕ) : mean (n+1) ≤ mean n + 1/3 := by
  have recv : (∑ k ∈ range (n+1), tail n k) = mean n + 1 := by
    rw [sum_range_succ', emptyTail]
    rfl
  have serv : (∑ k ∈ range (n+1), tail n (k+2)) ≤ mean n := by
    have h : (∑ k ∈ range (n+1), tail n (k+2)) + tail n 1 = mean n := by
      have e := sum_range_succ' (fun k => tail n (k+1)) (n+1)
      rw [sum_range_succ,sum_range_succ] at e
      rw [noExtra _ _ (by omega), noExtra _ _ (by omega)] at e
      simpa only [zero_add,add_zero,mean] using e.symm
    linarith [(bounds n 1).1]
  unfold mean
  simp only [tail, ← sum_div, sum_add_distrib, ← mul_sum]
  unfold mean at recv serv
  linarith

lemma meanLinear (n : ℕ) : mean n ≤ (n:ℝ)/3 := by
  induction n with
  | zero => simp [mean]
  | succ n ih =>
    push_cast
    linarith [meanStep n]

def q (k : ℕ) : ℝ := ⨆ n, tail n k

lemma tailLim (k : ℕ) : Tendsto (fun n => tail n k) atTop (𝓝 (q k)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => increasing n k))
    ⟨(1/2:ℝ)^k,by rintro _ ⟨n,rfl⟩; exact (bounds n k).2⟩

lemma later : Tendsto (fun n : ℕ => n+1) atTop atTop := by
  exact tendsto_atTop.2 (fun b => (eventually_ge_atTop b).mono (fun n hn => by omega))

lemma tailFixed (k : ℕ) : q k - 2*q (k+1) = q 0 - 2*q 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a := (tailLim (k+1)).comp (later)
    have b := ((tailLim k).add ((tailLim (k+2)).const_mul 2)).div_const 3
    have c : q (k+1) = (q k + 2*q (k+2))/3 :=
      tendsto_nhds_unique a (b.congr' (eventually_of_forall (fun n => rfl)))
    linarith

lemma tailValue (k : ℕ) : q k = (1/2:ℝ)^k := by
  have ht : Tendsto q atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := (0:ℝ)))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
      (eventually_of_forall (fun j => ge_of_tendsto (tailLim j)
        (eventually_of_forall (fun n => (bounds n j).1))))
      (eventually_of_forall (fun j => le_of_tendsto (tailLim j)
        (eventually_of_forall (fun n => (bounds n j).2))))
  have c : (0:ℝ)-2*0 = q 0 - 2*q 1 :=
    tendsto_nhds_unique (ht.sub ((ht.comp (later)).const_mul 2))
      ((tendsto_const_nhds (x := q 0-2*q 1)).congr'
        (eventually_of_forall (fun n => (tailFixed n).symm)))
  induction k with
  | zero =>
    rw [pow_zero]
    exact tendsto_nhds_unique (tailLim 0)
      (tendsto_const_nhds.congr' (eventually_of_forall (fun n => (emptyTail n).symm)))
  | succ k ih =>
    rw [pow_succ]
    have hx := tailFixed k
    rw [← c, ih] at hx
    linarith only [hx]

lemma meanLimit : Tendsto mean atTop (𝓝 1) := by
  have e (m : ℕ) : (∑ k ∈ range m, q (k+1)) = 1 - (1/2:ℝ)^m := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [sum_range_succ,ih,tailValue,pow_succ]
      ring
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have h : Tendsto (fun m : ℕ => 1 - (1/2:ℝ)^m) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    obtain ⟨m,hm⟩ := (h.eventually (Ioi_mem_nhds hb)).exists
    change b < 1 - (1/2:ℝ)^m at hm
    rw [← e] at hm
    have hsum : Tendsto (fun n => ∑ k ∈ range m, tail n (k+1)) atTop
        (𝓝 (∑ k ∈ range m, q (k+1))) :=
      tendsto_finset_sum _ (fun k _ => tailLim (k+1))
    filter_upwards [hsum.eventually (Ioi_mem_nhds hm), eventually_ge_atTop m] with n hn hmn
    exact lt_of_lt_of_le hn (sum_le_sum_of_subset_of_nonneg (range_mono hmn)
      (fun k _ _ => (bounds n (k+1)).1))
  · intro b hb
    exact eventually_of_forall (fun n => lt_of_le_of_lt (meanBounds n).2 hb)
end Exact468
#print axioms Exact468.meanLimit
#print axioms Exact468.meanLinear

