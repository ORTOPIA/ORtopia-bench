import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open private bit number bounded fills from WholeReference
open scoped BigOperators
namespace ChargeBound
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7600000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}


theorem rank {n : Nat} (j : Fin n) :
    (∑ i : Fin n, if i ≤ j then (1:ℝ) else 0) = number j := by
  simp only [Fin.le_def]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ j.val then (1:ℝ) else 0)]
  have e : (Finset.range n).filter (fun i => i ≤ j.val) = Finset.range (j.val+1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter,e,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  simp [number]
theorem mark (b : Bool) : (if b then 1 else 0 : ℝ) = bit b := rfl
theorem valbit (b : Bool) : bit b = 0 ∨ 1 ≤ bit b := by cases b <;> simp [bit]
theorem whole {α : Type} [Fintype α] (f : α → ℝ)
    (h : ∀ i, f i = 0 ∨ 1 ≤ f i) : (∑ i, f i) = 0 ∨ 1 ≤ ∑ i, f i := by
  by_cases e : ∀ i, f i = 0
  · left; simp [e]
  · push_neg at e
    obtain ⟨i,hi⟩ := e
    right
    refine le_trans ((h i).resolve_left hi) (Finset.single_le_sum ?_ (Finset.mem_univ i))
    intro j _
    rcases h j with z|z <;> linarith
theorem lb (u t D M : ℝ) (hn : 0 ≤ t) (hd : 0 < D) (hm : 0 < M)
    (z : u = 0 ∨ 1 ≤ u) : D*(1-u)-M*u ≤ t ↔ D*(1-u) ≤ t := by
  rcases z with z|z
  · simp [z]
  · have ht := (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr z)).trans hn
    exact ⟨fun _ => ht, fun _ => (sub_le_self _ (mul_nonneg hm.le (by linarith))).trans ht⟩
theorem absEq (a b r : ℝ) : |a-b| ≤ r ↔ bounded a b r := by
  rw [abs_le,bounded]
  constructor <;> rintro ⟨s,t⟩ <;> constructor <;> linarith
theorem absZero (a r : ℝ) : |a| ≤ r ↔ bounded a 0 r := by simpa using absEq a 0 r

def adj (f : H p → ℝ) : Prop :=
  ∀ i j : H p, i.val+1 = j.val → f j ≤ f i ∧ f i ≤ 1
theorem chain {f : H p → ℝ} (a : adj f) (i j : H p) (ij : i < j) :
    f j ≤ f i := by
  change i.val < j.val at ij
  by_cases h : i.val + 1 = j.val
  · exact (a i j h).1
  let m : H p := ⟨j.val-1,by omega⟩
  have d : m.val + 1 = j.val := by dsimp [m]; omega
  exact (a _ _ d).1.trans (chain a i m (by change i.val < j.val-1; omega))
termination_by j.val
decreasing_by exact Nat.lt_of_succ_le (Nat.le_of_eq d)
theorem cap {f : H p → ℝ} (a : adj f) (nn : ∀ i, 0 ≤ f i)
    (g : H p → ℝ) (gn : ∀ i, 0 ≤ g i) (budget : ∑ i, g i ≤ 1)
    (eq : (∑ i, f i) = ∑ i, number i*g i) (j : H p) : f j ≤ 1 := by
  by_cases h : j.val+1 < p.maxDepartures
  · exact (a j ⟨_,h⟩ rfl).2
  by_cases e : 0 < j.val
  · let i : H p := ⟨j.val-1,by omega⟩
    have w := a i j (by dsimp [i]; omega)
    exact w.1.trans w.2
  refine le_trans (Finset.single_le_sum (fun i _ => nn i) (Finset.mem_univ j)) ?_
  rw [eq]
  refine le_trans (Finset.sum_le_sum ?_) budget
  intro i _
  have u : i.val = 0 := by omega
  simp [number,u]
theorem bitPos (b : Bool) : 0 ≤ bit b := by unfold bit; split <;> norm_num
theorem fillBit (x : Plan p) (k : K p) (h : H p) :
    fills x h k = 0 ∨ 1 ≤ fills x h k := whole _ (fun b => valbit _)
theorem norm (d : Input p) (x : Plan p) :
    (submitted p).value d x = (model p).value d x := by
  dsimp only [submitted,model]
  simp only [Finset.mul_sum]
theorem pointwise (d : Input p) (x : Plan p) (ok : (model p).accepts d) :
    (submitted p).feasible d x ↔ (model p).feasible d x ∧ ∀ b, d.soc b + x.addedSOC b ≤ 100 := by
  have hd : 0 < d.duration := ok.2.1
  have hm : 0 < d.bigM := ok.2.2.2.1
  have bus (b : B p) := whole (fun h => ∑ k, bit (x.assigned b h k))
    (fun h => whole _ (fun k => valbit _))
  have seqs (h : H p) (k : K p) : (number h - 1/2) * x.headway k =
    x.headway k * (number h - 1/2) := mul_comm _ _
  have start (i : I p) : number i - 1 = (i.val : ℝ) := by simp [number]
  have ch : d.chargeRate * d.duration = d.duration * d.chargeRate := mul_comm _ _
  have row (h : H p) (k : K p) : (∑ b, bit (x.assigned b h k)) = fills x h k := rfl
  dsimp only [submitted,model]
  simp only [div_one,rank,mark,row,seqs,start,← mul_div_assoc,ch,ge_iff_le]
  constructor
  · rintro ⟨one,oneTrip,prefixes,sel,cnt,cnt2,head,serv,pre,lo,up,lo2,up2,low,high,align,arr,soc,energy,
      charge,cellA,cellB,rate,dev,emp,defic,tripN,busN,addN,cntN,headN,devN,empN,defN⟩
    refine ⟨⟨defN,?_,?_,charge⟩,soc⟩
    · intro k
      refine ⟨devN k,empN k,headN k,cntN k,(absZero _ _).mp (dev k),?_,
        (cnt k).symm,(cnt2 k).symm,sel k,(head k).symm,?_,?_,?_⟩
      · rw [←cnt k]
        exact (absZero _ _).mp (emp k)
      · rw [←cnt k]; exact serv k
      · intro h j e
        exact ⟨prefixes k h j (by change h.val < j.val; omega),oneTrip k h⟩
      · intro h
        refine ⟨tripN k h,(lb _ _ _ _ (tripN k h) hd hm (fillBit x k h)).mpr (lo2 k h),up k h,lo k h,up2 k h,?_⟩
        rw [←cnt k]; exact pre k h
    · intro b
      exact ⟨one b,busN b,⟨(lb _ _ _ _ (busN b) hd hm (bus b)).mpr (low b),high b⟩,
        addN b,rate b,fun i => ⟨cellA b i,cellB b i⟩,fun h k => ⟨defic b h k,
          (absEq _ _ _).mp (align b h k),arr b h k,energy b h k,soc b⟩⟩
  · rintro ⟨⟨defN,r,t,charge⟩,soc⟩
    have c (k : K p) := (r k).2.2.2.2.2.2
    have h (k : K p) := (c k).2.2.2.2
    have w (k : K p) := (h k).2.2
    have z (b : B p) := (t b).2.2.2.2.2.2
    refine ⟨fun b => (t b).1,?_,fun k i j e => chain (p:=p) (f:=fun i => fills x i k) (h k).2.1 i j e,
      fun k => (c k).2.2.1,fun k => (c k).1.symm,fun k => (c k).2.1.symm,fun k => (c k).2.2.2.1.symm,
      ?_,?_,fun k i => (w k i).2.2.2.1,fun k i => (w k i).2.2.1,?_,fun k i => (w k i).2.2.2.2.1,
      ?_,fun b => (t b).2.2.1.2,fun b i k => (absEq _ _ _).mpr (z b i k).2.1,fun b i k => (z b i k).2.2.1,
      soc,fun b i k => (z b i k).2.2.2.1,charge,fun b i => ((t b).2.2.2.2.2.1 i).1,
      fun b i => ((t b).2.2.2.2.2.1 i).2,fun b => (t b).2.2.2.2.1,
      fun k => (absZero _ _).mpr (r k).2.2.2.2.1,?_,fun b i k => (z b i k).1,
      fun k i => (w k i).1,fun b => (t b).2.1,fun b => (t b).2.2.2.1,fun k => (r k).2.2.2.1,
      fun k => (r k).2.2.1,fun k => (r k).1,fun k => (r k).2.1,defN⟩
    · intro k j
      exact cap (p:=p) (f:=fun i => fills x i k) (h k).2.1
        (fun i => Finset.sum_nonneg (fun _ _ => bitPos _)) (fun i => bit (x.countSelected i k))
        (fun _ => bitPos _) (c k).2.2.1 ((c k).1.trans (c k).2.1.symm) j
    · intro k; rw [←(c k).1]; exact (h k).1
    · intro k i; rw [←(c k).1]; exact (w k i).2.2.2.2.2
    · intro k i; exact (lb _ _ _ _ (w k i).1 hd hm (fillBit x k i)).mp (w k i).2.1
    · intro b; exact (lb _ _ _ _ (t b).2.1 hd hm (bus b)).mp (t b).2.2.1.1
    · intro k; rw [←(c k).1]; exact (absZero _ _).mpr (r k).2.2.2.2.2.1

-- Statement line 11 bounds each bus, even if H×K is empty.
def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with feasible := fun d x => (model p).feasible d x ∧ ∀ b, d.soc b + x.addedSOC b ≤ 100}
abbrev candGraph (p : Parameter) := submitted p
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    exact ⟨x,(pointwise d x ok).mpr hx,rfl,norm d x⟩
  · intro d ok x hx
    exact ⟨x,(pointwise d x ok).mp hx,rfl,(norm d x).symm⟩

theorem strictWhenActive (p : Parameter) (h : H p) (k : K p) :
    Equivalent (model p) (submitted p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    refine ⟨x,(pointwise d x ok).mpr ⟨hx,?_⟩,rfl,norm d x⟩
    intro b
    exact ((hx.2.2.1 b).2.2.2.2.2.2 h k).2.2.2.2
  · intro d ok x hx
    exact ⟨x,((pointwise d x ok).mp hx).1,rfl,(norm d x).symm⟩

abbrev sample : Parameter := ⟨1,0,0,3⟩
def sampleD : Input sample :=
  ⟨3,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 100,fun _ => 1,fun _ => 1,1,0,1,1,1,1,1,1,100⟩
def sampleX : Plan sample :=
  ⟨fun _ _ _ => false,fun _ _ => false,fun _ _ => false,fun _ i => decide (i.val = 1),
   fun _ _ => 0,fun _ => 3,fun _ => 1,fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,0⟩
theorem legalData : (model sample).accepts sampleD := by norm_num [model,sample,sampleD]
theorem overcharge : (model sample).feasible sampleD sampleX := by
  dsimp only [model,sampleD,sampleX,sample]
  norm_num [bit,bounded,number,B,H,K,I,Fin.forall_fin_succ,Fin.sum_univ_zero,Fin.sum_univ_succ,Fin.val_succ]
  exact Finset.card_pos.mpr ⟨(1:Fin 3),Finset.mem_filter.mpr ⟨Finset.mem_univ _,by decide⟩⟩
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine refOnly (a:=model sample) (b:=submitted sample) sampleD sampleX legalData overcharge ?_ (h sample)
  rintro ⟨y,hy,hp,_⟩
  change y = sampleX at hp
  subst y
  have bad := ((pointwise _ _ legalData).mp hy).2 0
  norm_num [sampleD,sampleX] at bad
theorem full (d : Input p) (ok : (model p).accepts d) (y : Plan p) (v : Value p) :
    Reachable (refGraph p) d y v ↔ Reachable (candGraph p) d y v :=
  (operational p).2 d ok y v
end
end ChargeBound
#print axioms ChargeBound.rank
#print axioms ChargeBound.lb
#print axioms ChargeBound.cap
#print axioms ChargeBound.chain
#print axioms ChargeBound.norm
#print axioms ChargeBound.pointwise
#print axioms ChargeBound.operational
#print axioms ChargeBound.strictWhenActive
#print axioms ChargeBound.legalData
#print axioms ChargeBound.overcharge
#print axioms ChargeBound.separation

#print axioms ChargeBound.full
