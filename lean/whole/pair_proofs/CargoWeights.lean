import Submission
import PlanGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace CargoWeights
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}


-- These hypotheses concern physical input units. In particular no sign
-- rule for tariff breakpoints is assumed, even on unused classes.
def physical (d : Input p) : Prop :=
  0 ≤ d.minQuantity ∧ ∀ i, 0 ≤ d.density i ∧ 0 ≤ d.emptyFactor i ∧ 0 ≤ d.emptyDensity i

theorem mark (b : Bool) : (if b then (1:ℝ) else 0) = bit b := rfl
theorem nonneg (b : Bool) : 0 ≤ bit b := by cases b <;> norm_num [bit]

theorem count {n : Nat} (i : Fin n) :
    (∑ j, if j ≤ i then (1:ℝ) else 0) = (i.val:ℝ)+1 := by
  have e : (Finset.univ.filter (fun j : Fin n => j ≤ i)) = Finset.Iic i := by ext; simp
  rw [←Finset.sum_filter,e,Finset.sum_const,nsmul_eq_mul,mul_one,Fin.card_Iic]
  simp

theorem halfA {n : Nat} (i : Fin n) (k : Nat) :
    (i.val:ℝ)+1 ≤ ↑k ↔ i.val < k := by
  rw [←Nat.cast_one (R := ℝ),←Nat.cast_add,Nat.cast_le]
  exact Iff.rfl
theorem halfB {n : Nat} (i : Fin n) (k : Nat) :
    (i.val:ℝ)+1 > ↑k ↔ k ≤ i.val := by
  rw [gt_iff_lt,←not_le,halfA,not_lt]
theorem pair {n : Nat} (j t : Fin n) (k : Nat) :
    (t.val:ℝ)+1 = (j.val:ℝ)+1 + ↑k ↔ j.val+k = t.val := by
  rw [←Nat.cast_one (R := ℝ),←Nat.cast_add,←Nat.cast_add,←Nat.cast_add,Nat.cast_inj]
  omega

theorem except (b x y : Bool) :
    (b = false → x = y) ↔ |bit x - bit y| ≤ bit b := by
  cases b <;> cases x <;> cases y <;> norm_num [bit]
theorem whole (p : Parameter) :
    (↑(2*(p.extraHalfDays+1)) : ℝ) = days p := by simp [days]
theorem groupWeight (d : Input p) (x : Plan p) (z : Fin p.zones) (i : Supplier p) (t : Day p) :
    d.zoneShare i z * d.density i * d.volume i * x.quantity i t 2 =
      d.zoneShare i z * weight d x i t ltl := by simp only [weight,ltl,mul_assoc]

theorem cost (d : Input p) (x : Plan p) :
    (submitted p).value d x = (model p).value d x := by
  dsimp only [submitted,model,objective,weight,emptyWeight]
  simp only [Supplier,Day,Mode,ltl,mark,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,
    Finset.sum_add_distrib,Finset.mul_sum,days]
  ac_rfl

theorem nle (a b : Nat) : a ≤ b ↔ (a : ℝ) ≤ (b:ℝ) := by simp
theorem nge (a b : Nat) : a ≥ b ↔ (a : ℝ) ≥ (b:ℝ) := by simp
theorem castIf (P : Prop) [Decidable P] (a b : Nat) :
    ((if P then a else b : Nat) : ℝ) = if P then (a:ℝ) else (b:ℝ) := by split <;> rfl
theorem flag (b : Bool) : ((↑(1-(if b then 1 else 0 : Nat))) : ℝ) = 1-bit b := by
  cases b <;> norm_num [bit]

theorem constraints (d : Input p) (ok : (model p).accepts d) (ph : physical d) (x : Plan p) :
    (submitted p).feasible d x ↔ feasible d x := by
  dsimp only [submitted]
  simp only [mark,count,halfA,halfB,pair,except,whole,groupWeight]
  simp only [Nat.cast_add,Nat.cast_sum]
  constructor
  · rintro ⟨all,cover,bal,excl,u,sel,mf,mc,ml,pairs,cap,half,first,second,mode,freq,counted,
      gate,cesGate,res,vol,wt,ev,ew,lim,minimum,zv,zw,freight,empty,cs,init,stock⟩
    have second' (i : Supplier p) := (nge _ _).mp (second i)
    simp only [Nat.cast_sum,flag,castIf,Nat.cast_zero,Nat.cast_one,mark] at second'
    simp only [nge,Nat.cast_sum,flag,castIf,Nat.cast_zero,Nat.cast_one,mark] at first mode
    simp only [nle,Nat.cast_sum,castIf,Nat.cast_zero,Nat.cast_one,mark] at excl
    have lower (i : Supplier p) (j : Day p) (m : Mode) :
        (if m = ltl then bit (x.dispatch i j m)/days p else
          d.minQuantity / d.volume i * bit (x.dispatch i j m)) ≤ x.quantity i j m := by
      have e : m = ftl ∨ m = ces ∨ m = ltl := by
        fin_cases m <;> decide
      rcases e with rfl|rfl|rfl
      · rw [if_neg (by decide)]; exact mf i j
      · rw [if_neg (by decide)]; exact mc i j
      · rw [if_pos rfl]; exact ml i j
    have nn (i : Supplier p) (j : Day p) (m : Mode) : 0 ≤ x.quantity i j m := by
      apply le_trans _ (lower i j m)
      split
      · exact div_nonneg (nonneg _) (by unfold days; positivity)
      · exact mul_nonneg (div_nonneg ph.1 (ok.1 i).le) (nonneg _)
    have wn (i : Supplier p) (j : Day p) (m : Mode) : 0 ≤ weight d x i j m :=
      mul_nonneg (mul_nonneg (ph.2 i).1 (ok.1 i).le) (nn i j m)
    have en (i : Supplier p) (j : Day p) (m : Mode) : 0 ≤ emptyWeight d x i j m :=
      mul_nonneg (mul_nonneg (mul_nonneg (ph.2 i).2.1 (ph.2 i).2.2) (ok.1 i).le) (nn i j m)
    refine ⟨?_,?_,fun j => ⟨gate j,cesGate j⟩,res,fun j z => ⟨zv z j,zw z j⟩⟩
    · intro i j
      exact ⟨excl i j,fun m => ⟨nn i j m,u i j m,fun h => (sel i j m h).symm,lower i j m⟩,
        vol i j,wt i j,ev i j,ew i j,lim i j,minimum i j,
        (freight i j).1,(freight i j).2,(empty i j).1,(empty i j).2,
        (cs i j).1,(cs i j).2,wn _ _ _,wn _ _ _,en _ _ _⟩
    · intro i
      exact ⟨all i,init i,fun j => ⟨stock i j,cover i j,bal i j,counted i j⟩,
        fun j t m => pairs i m j t, cap i,half i,freq i,first i,second' i,mode i⟩
  · rintro ⟨a,b,c,r,z⟩
    have locals (i : Supplier p) (j : Day p) := (a i j).2.1
    have boxes (i : Supplier p) (j : Day p) := (a i j).2.2
    have classes (i : Supplier p) (j : Day p) := (boxes i j).2.2.2.2.2.2
    have daysOk (i : Supplier p) := (b i).2.2.1
    have extra (i : Supplier p) := (b i).2.2.2
    refine ⟨fun i => (b i).1,fun i j => (daysOk i j).2.1,fun i j => (daysOk i j).2.2.1,
      ?_,fun i j m => (locals i j m).2.1,fun i j m h => ((locals i j m).2.2.1 h).symm,
      ?_,?_,?_,fun i m j t => (extra i).1 j t m,fun i => (extra i).2.1,fun i => (extra i).2.2.1,
      ?_,?_,?_,
      fun i => (extra i).2.2.2.1,fun i j => (daysOk i j).2.2.2,fun j => (c j).1,fun j => (c j).2,r,
      fun i j => (boxes i j).1,fun i j => (boxes i j).2.1,fun i j => (boxes i j).2.2.1,
      fun i j => (boxes i j).2.2.2.1,fun i j => (boxes i j).2.2.2.2.1,fun i j => (boxes i j).2.2.2.2.2.1,
      fun h j => (z j h).1,fun h j => (z j h).2,fun i j => ⟨(classes i j).1,(classes i j).2.1⟩,
      fun i j => ⟨(classes i j).2.2.1,(classes i j).2.2.2.1⟩,
      fun i j => ⟨(classes i j).2.2.2.2.1,(classes i j).2.2.2.2.2.1⟩,
      fun i => (b i).2.1,fun i j => (daysOk i j).1⟩
    · simp only [nle,Nat.cast_sum,flag,castIf,Nat.cast_zero,Nat.cast_one,mark]
      exact fun i j => (a i j).1
    · intro i j; exact (locals i j ftl).2.2.2
    · intro i j; exact (locals i j ces).2.2.2
    · intro i j; exact (locals i j ltl).2.2.2
    · simp only [nge,Nat.cast_sum,flag,castIf,Nat.cast_zero,Nat.cast_one,mark]
      exact fun i => (extra i).2.2.2.2.1
    · intro i; rw [nge]
      simp only [Nat.cast_sum,flag,castIf,Nat.cast_zero,Nat.cast_one,mark]
      exact (extra i).2.2.2.2.2.1
    · simp only [nge,Nat.cast_sum,flag,castIf,Nat.cast_zero,Nat.cast_one,mark]
      exact fun i => (extra i).2.2.2.2.2.2
def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with accepts := fun d => (model p).accepts d ∧ physical d}
abbrev candGraph (p : Parameter) := submitted p
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨x,(constraints d ok.1 ok.2 x).mpr hx,rfl,cost d x⟩
  · intro d ok x hx
    exact ⟨x,(constraints d ok.1 ok.2 x).mp hx,rfl,(cost d x).symm⟩
theorem pointwise (d : Input p) (ok : (model p).accepts d) (ph : physical d)
    (x : Plan p) (v : Value p) :
    Reachable (model p) d x v ↔ Reachable (submitted p) d x v :=
  (operational p).2 d ⟨ok,ph⟩ x v

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  let p : Parameter := ⟨1,0,1,1,1,1,1⟩
  let d : Input p := ⟨fun _ => 1,fun _ => 0,fun _ => -1,fun _ => 0,fun _ => 0,
    fun _ => 0,fun _ => 0,0,fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,0,0,1,1,
    fun _ _ => 0,fun _ => 1,fun _ _ => 0,1,1,0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,
    fun _ => -1,fun _ => 0,fun _ => 0⟩
  let x : Plan p := ⟨fun _ => 1,fun _ _ m => decide (m.val = 1),
    fun _ _ m => if m.val = 1 then 1/2 else 0,fun _ => 0,fun _ _ => 0,fun _ => false,
    fun _ _ => false,fun _ => ⟨0, by decide⟩,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,
    fun _ _ => ⟨0, by decide⟩,fun _ _ => ⟨0, by decide⟩,fun _ _ => ⟨0,by decide⟩⟩
  refine candOnly (a := model p) (b := submitted p) d x ?_ ?_ ?_ (h p)
  · norm_num [model,d,p]
  · dsimp only [submitted,x,d,p]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
    norm_num [Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · rintro ⟨y,hy,hp,_⟩
    change y = x at hp
    subst y
    have bad := hy.1 ⟨0,by decide⟩ ⟨0,by decide⟩
    norm_num [x,d,p,shipping,weight,emptyWeight,bit,ces,Mode,days] at bad
theorem full (d : Input p) (h : (model p).accepts d) (v : physical d) (y : Plan p) (b : Value p) :
    Reachable (model p) d y b ↔ Reachable (submitted p) d y b := pointwise d h v y b
end
end CargoWeights
#print axioms CargoWeights.count
#print axioms CargoWeights.halfA
#print axioms CargoWeights.halfB
#print axioms CargoWeights.pair
#print axioms CargoWeights.except
#print axioms CargoWeights.cost
#print axioms CargoWeights.constraints
#print axioms CargoWeights.operational
#print axioms CargoWeights.pointwise
#print axioms CargoWeights.separation

#print axioms CargoWeights.full
