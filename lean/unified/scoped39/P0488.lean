/- The benchmark is constrained to choose q ≤ 1/2. Its lower bound
   quantifies over *all* q ≥ 0, including q = 1. The same ordinary
   deterministic law gives incompatible bounds, regardless of the policy. -/
noncomputable section
namespace Scope39
open WholeReference Sixteen
open scoped BigOperators
set_option maxHeartbeats 5000000

def b : GInput par := { Sixteen.d with upper := 1/2 }

theorem acceptedInput : (gold par).accepts b := by
  refine ⟨by decide,by norm_num [b],zero_le_one,zero_le_one,?_,?_,?_,
    fun _ => Sixteen.accepted.2.2.2.2.2.2.2 rfl⟩ <;>
    norm_num [par,b,Sixteen.d,Fin.sum_univ_one]

theorem best (l : Learner par) (ha : l.active = Finset.univ) :
    largest b l = 1/2 := by
  rw [largest,ha]
  refine IsGreatest.csSup_eq ⟨?_,?_⟩
  · exact ⟨⟨4,by decide⟩,Finset.mem_univ _,by norm_num [quantity,par,b]⟩
  · rintro _ ⟨k,_,rfl⟩
    have bound : k.val ≤ 4 := Nat.le_of_lt_succ k.isLt
    have hr : (k.val:ℝ) ≤ 4 := by exact_mod_cast bound
    norm_num [quantity,b,par]
    linarith

theorem implement (n : ℕ) (h : List (Observation par)) (i : ℝ)
    (v : Pipeline par) (l : Learner par) (ha : l.active = Finset.univ) (he : l.epoch=1)
    (hl : l.age+n ≤ 16) :
    implements b (fun _ => 1/2) n h i v l := by
  induction n generalizing h i v l with
  | zero => trivial
  | succ n ih =>
    rw [implements]
    intro o
    have no : l.age + 1 ≠ b.epochLength l.epoch := by
      rw [he]
      change l.age + 1 ≠ 32
      omega
    refine ⟨(best l ha).symm,?_⟩
    apply ih
    · simp only [learn,if_neg no,ha]
    · simp only [learn,if_neg no]
      exact he
    · simp only [learn,if_neg no]
      omega

theorem bill (x : (submitted par).Raw b) (hx : (submitted par).feasible b x)
    (q : ℝ) (hq : 0 ≤ q) (n : ℕ) (i : ℝ) (v : Pipeline par) (h : List (Observation par)) :
    x.2.2.2.1 q n i v = physical Sixteen.d (fun _ => q) n h i v := by
  induction n generalizing i v h with
  | zero => exact (hx.2.2.2.2.1 q 0 i v hq).1
  | succ n ih =>
    rw [(hx.2.2.2.2.1 q n i v hq).2,physical]
    apply Finset.sum_congr rfl
    intro o _
    dsimp only
    rw [if_pos (show b.mass o > 0 from zero_lt_one),Sixteen.plug,Sixteen.step]
    simp only [max_comm]
    rw [Sixteen.independent,ih _ _ []]
    rfl

theorem valid :
    (WholeReference.model par).accepts b ∧
    (∃ a, (WholeReference.model par).feasible b a) ∧
    ¬ (∃ x, (submitted par).feasible b x) := by
  refine ⟨acceptedInput,⟨fun _ => 1/2,fun _ =>
    implement 16 [] 0 (fun _ => 0) (first par) rfl rfl (by decide)⟩,?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨⟨hq,hhalf⟩,_,upper,lower⟩ := hx.2.2.2.2.2
  let q := x.2.2.2.2.1
  let v := x.2.2.2.2.2
  change q ≤ 1/2 at hhalf
  obtain ⟨m,hm⟩ := upper (1/8) (by norm_num)
  obtain ⟨n,hn,hn'⟩ := lower 1 (1/8) ⟨zero_le_one,by norm_num⟩ 4
  have hi := hm m le_rfl
  change x.2.2.2.1 q (m+1) 0 (fun _ => 0) / ((m:ℝ)+1) ≤ v+1/8 at hi
  change v-1/8 ≤ x.2.2.2.1 1 (n+1) 0 (fun _ => 0) / ((n:ℝ)+1) at hn'
  rw [bill x hx q hq _ _ _ [],Sixteen.total,div_le_iff (by positivity)] at hi
  rw [bill x hx 1 zero_le_one _ _ _ [],Sixteen.total,min_self,
    le_div_iff (by positivity)] at hn'
  have a : 11/8 ≤ v := by
    by_contra contra
    have lt := lt_of_not_ge contra
    have h : min q 1 ≤ 1/2 := (min_le_left q 1).trans hhalf
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have n4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith
end Scope39
end
#print axioms Scope39.valid
