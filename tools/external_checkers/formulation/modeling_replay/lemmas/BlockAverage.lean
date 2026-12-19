import Mathlib.Tactic
set_option maxHeartbeats 800000
open Filter
open scoped Topology
namespace BlockAverage
def start : ℕ → ℕ
  | 0 => 0
  | k+1 => start k + (k+1)
theorem inc : StrictMono start := strictMono_nat_of_lt_succ (fun k => by simp [start])
theorem triangular (k : ℕ) : 2 * start k = k * (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 2*(start k+(k+1))=(k+1)*(k+1+1)
    rw [Nat.mul_add,ih]
    ring
theorem interval (n : ℕ) : ∃ k, start k ≤ n ∧ n < start (k+1) := by
  induction n with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨k,hk,hz⟩ := ih
    by_cases h : n+1 < start (k+1)
    · exact ⟨k,by omega,h⟩
    · have e : n+1 = start (k+1) := by omega
      exact ⟨k+1,e.ge,e.trans_lt (inc (show k+1 < k+1+1 by omega))⟩
theorem cutoffs (v : ℝ) (hv : v ≤ 1) (err : ℕ → ℝ)
    (herr : Tendsto err atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
      ∀ E : ℕ → ℝ, Monotone E → E 0 = 0 →
      (∀ k : ℕ, ((k+1:ℕ):ℝ)*(v-err (k+1)) ≤ E (start (k+1)) - E (start k)) →
      ∀ n ≥ N, v-ε ≤ E n / (n:ℝ) := by
  intro eps heps
  let d : ℝ := eps/3
  have dp : 0<d := by dsimp [d]; positivity
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((tendsto_order.1 herr).2 d dp)
  obtain ⟨L,hL⟩ := exists_nat_gt (2/d)
  let K := max J L
  obtain ⟨C,hC⟩ := exists_nat_gt ((start K : ℝ)/d)
  let N := max 1 (max (start K) C)
  refine ⟨N,by dsimp [N]; omega,?_⟩
  intro E mono E0 block n hn
  have npos : 0<n := by dsimp [N] at hn; omega
  have ns : start K ≤ n := by dsimp [N] at hn; omega
  have nC : C ≤ n := by dsimp [N] at hn; omega
  obtain ⟨k,hk,hnk⟩ := interval n
  have kK : K ≤ k := by
    by_contra! h
    have contra := inc.monotone (show k+1≤K by omega)
    omega
  have telescope : ∀ t ≥ K, (v-d)*((start t:ℝ)-(start K:ℝ)) ≤ E (start t)-E (start K) := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      have errt := hJ (t+1) (show J ≤ t+1 by dsimp [K] at ht; omega)
      have b := block t
      have gap := mul_nonneg (show (0:ℝ) ≤ (t+1:ℕ) by positivity) (sub_nonneg.mpr errt.le)
      have adj : ((t+1:ℕ):ℝ)*(v-d) ≤ E (start (t+1))-E (start t) := by linarith only [b,gap]
      calc
        _ = (v-d)*((start t:ℝ)-(start K:ℝ)) + ((t+1:ℕ):ℝ)*(v-d) := by
          rw [show start (t+1) = start t + (t+1) from rfl, Nat.cast_add]; ring
        _ ≤ _ := (add_le_add ih adj).trans (by ring_nf; rfl)
  have t := telescope k kK
  have Epos : 0 ≤ E (start K) := E0 ▸ mono (Nat.zero_le (start K))
  have Ekn := mono hk
  have eK : (start K:ℝ) ≤ d*(n:ℝ) := by
    have c : (start K:ℝ)/d < (n:ℝ) := hC.trans_le (by exact_mod_cast nC)
    linarith [(div_lt_iff dp).mp c]
  have kL : L ≤ k := by dsimp [K] at kK; omega
  have boundK : 2 ≤ (k:ℝ)*d := by
    exact ((div_lt_iff dp).mp (hL.trans_le (by exact_mod_cast kL))).le
  have tri : (2:ℝ)*(start k:ℝ) = (k:ℝ)*((k:ℝ)+1) := by exact_mod_cast triangular k
  have nlow : (start k:ℝ) ≤ (n:ℝ) := by exact_mod_cast hk
  have ntail : (n:ℝ) - (start k:ℝ) ≤ (k:ℝ)+1 := by
    have h : n ≤ start k+(k+1) := hnk.le
    exact_mod_cast (show (n:ℤ)-(start k:ℤ) ≤ (k:ℤ)+1 by omega)
  have etail : (n:ℝ)-(start k:ℝ) ≤ d*(n:ℝ) := by
    have a := mul_le_mul_of_nonneg_right boundK (show (0:ℝ)≤(k:ℝ)+1 by positivity)
    have b := mul_le_mul_of_nonneg_left nlow dp.le
    linarith only [ntail,a,b,congrArg (fun x : ℝ => d*x) tri]
  have av1 : v-d ≤ 1 := by linarith
  have nt := mul_le_mul_of_nonneg_right av1 (sub_nonneg.mpr nlow)
  have st := mul_le_mul_of_nonneg_right av1 (show (0:ℝ) ≤ start K by positivity)
  apply (le_div_iff (show (0:ℝ)<n by exact_mod_cast npos)).2
  have ee : eps=3*d := by dsimp [d]; ring
  rw [ee]
  linarith only [t,Epos,Ekn,eK,etail,nt,st]
theorem eventualCutoffs {T : Type*} (v : ℝ) (hv : v ≤ 1) (E : T → ℕ → ℝ)
    (hmono : ∀ t, Monotone (E t)) (hzero : ∀ t, E t 0=0)
    (hblock : ∀ d : ℝ, 0<d → ∃ J : ℕ, ∀ k ≥ J, ∀ t : T,
       ((k+1:ℕ):ℝ)*(v-d) ≤ E t (start (k+1))-E t (start k)) :
    ∀ eps : ℝ, 0<eps → ∃ N : ℕ, 0<N ∧ ∀ n ≥ N, ∀ t:T, v-eps ≤ E t n / (n:ℝ) := by
  intro eps heps
  let d : ℝ := eps/3
  have dp : 0<d := by dsimp [d]; positivity
  obtain ⟨J,hJ⟩ := hblock d dp
  obtain ⟨L,hL⟩ := exists_nat_gt (2/d)
  let K := max J L
  obtain ⟨C,hC⟩ := exists_nat_gt ((start K : ℝ)/d)
  let N := max 1 (max (start K) C)
  refine ⟨N,by dsimp [N]; omega,?_⟩
  intro n hn opp
  have mono := hmono opp
  have E0 := hzero opp
  have npos : 0<n := by dsimp [N] at hn; omega
  have ns : start K ≤ n := by dsimp [N] at hn; omega
  have nC : C ≤ n := by dsimp [N] at hn; omega
  obtain ⟨k,hk,hnk⟩ := interval n
  have kK : K ≤ k := by
    by_contra! h
    have contra := inc.monotone (show k+1≤K by omega)
    omega
  have telescope : ∀ t ≥ K, (v-d)*((start t:ℝ)-(start K:ℝ)) ≤ E opp (start t)-E opp (start K) := by
    intro t ht
    induction t,ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      have b := hJ t (show J ≤ t by dsimp [K] at ht; omega) opp
      calc
        _ = (v-d)*((start t:ℝ)-(start K:ℝ)) + ((t+1:ℕ):ℝ)*(v-d) := by
          rw [show start (t+1) = start t + (t+1) from rfl, Nat.cast_add]; ring
        _ ≤ _ := (add_le_add ih b).trans (by ring_nf; rfl)
  have t := telescope k kK
  have Epos : 0 ≤ E opp (start K) := E0 ▸ mono (Nat.zero_le (start K))
  have Ekn := mono hk
  have eK : (start K:ℝ) ≤ d*(n:ℝ) := by
    have c : (start K:ℝ)/d < (n:ℝ) := hC.trans_le (by exact_mod_cast nC)
    linarith [(div_lt_iff dp).mp c]
  have kL : L ≤ k := by dsimp [K] at kK; omega
  have boundK : 2 ≤ (k:ℝ)*d := by
    exact ((div_lt_iff dp).mp (hL.trans_le (by exact_mod_cast kL))).le
  have tri : (2:ℝ)*(start k:ℝ) = (k:ℝ)*((k:ℝ)+1) := by exact_mod_cast triangular k
  have nlow : (start k:ℝ) ≤ (n:ℝ) := by exact_mod_cast hk
  have ntail : (n:ℝ) - (start k:ℝ) ≤ (k:ℝ)+1 := by
    have h : n ≤ start k+(k+1) := hnk.le
    exact_mod_cast (show (n:ℤ)-(start k:ℤ) ≤ (k:ℤ)+1 by omega)
  have etail : (n:ℝ)-(start k:ℝ) ≤ d*(n:ℝ) := by
    have a := mul_le_mul_of_nonneg_right boundK (show (0:ℝ)≤(k:ℝ)+1 by positivity)
    have b := mul_le_mul_of_nonneg_left nlow dp.le
    linarith only [ntail,a,b,congrArg (fun x : ℝ => d*x) tri]
  have av1 : v-d ≤ 1 := by linarith
  have nt := mul_le_mul_of_nonneg_right av1 (sub_nonneg.mpr nlow)
  have st := mul_le_mul_of_nonneg_right av1 (show (0:ℝ) ≤ start K by positivity)
  apply (le_div_iff (show (0:ℝ)<n by exact_mod_cast npos)).2
  have ee : eps=3*d := by dsimp [d]; ring
  rw [ee]
  linarith only [t,Epos,Ekn,eK,etail,nt,st]
#print axioms cutoffs
#print axioms eventualCutoffs
end BlockAverage
