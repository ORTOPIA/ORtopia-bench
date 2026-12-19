import WholeReference
import NativeTransfer
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open WholeReference
open private root total service arrival travel inBatch onChain utilization from WholeReference
open scoped BigOperators Classical
namespace NativeBatch
noncomputable section
theorem roots (v : ℝ) : root v=Real.sqrt v := by
  unfold root
  split
  · rename_i h
    obtain ⟨hn,hs⟩:=Classical.choose_spec h
    exact ((Real.sqrt_eq_iff_sq_eq (by rw [←hs];positivity) hn).mpr (by simpa [pow_two] using hs)).symm
  · rename_i h
    have neg : v<0 := by
      by_contra! hv
      exact h ⟨_,Real.sqrt_nonneg _,by simpa [pow_two] using Real.sq_sqrt hv⟩
    exact (Real.sqrt_eq_zero_of_nonpos neg.le).symm
theorem quotient (a b q : Nat) (hb : 0<b) :
    a/b=q ↔ q*b≤a ∧ a<(q+1)*b := by
  constructor
  · rintro rfl
    exact ⟨Nat.div_mul_le_self _ _,by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ a hb⟩
  · rintro ⟨lo,hi⟩;exact Nat.div_eq_of_lt_le lo hi
def batch {p} (j : Batch p) (r : Order p) :=
  j.val*p.batchSize<r.val+1 ∧ r.val+1≤(j.val+1)*p.batchSize
theorem indexedBatch {p} (j : Batch p) (r : Order p) (hq : 0<p.batchSize) :
    batch j r ↔ inBatch j r := by
  unfold batch inBatch
  rw [quotient _ _ _ hq]
  omega
def chain {p} (j : Batch p) (i b : Nat) :=
  b=j.val ∨ ∃ k, 1≤k ∧ k≤i ∧ b+k*p.drivers=j.val
theorem chainIff {p} (j : Batch p) (i b : Nat) : chain j i b ↔ onChain j i b := by
  unfold chain onChain
  constructor
  · rintro (h|⟨k,_,hi,h⟩)
    · exact ⟨0,Nat.zero_le _,by simpa using h⟩
    · exact ⟨k,hi,h⟩
  · rintro ⟨k,hi,h⟩
    cases k with
    | zero => exact Or.inl (by simpa using h)
    | succ k => exact Or.inr ⟨k+1,by omega,hi,h⟩
theorem customerChain {p} (j : Batch p) (i : Nat) (r : Order p) (hq : 0<p.batchSize) :
   (∃ b : Batch p,chain j i b.val ∧ batch b r) ↔ onChain j i (r.val/p.batchSize) := by
  constructor
  · rintro ⟨b,hb,hr⟩
    rw [show r.val/p.batchSize=b.val from (indexedBatch b r hq).mp hr]
    exact (chainIff ..).mp hb
  · intro h
    let b : Batch p := ⟨r.val/p.batchSize,(Nat.div_lt_iff_lt_mul hq).mpr r.isLt⟩
    exact ⟨b,(chainIff ..).mpr h,(indexedBatch b r hq).mpr rfl⟩
theorem allRounds {p} (j : Batch p) (nd : 0<p.drivers) :
    j.val/p.drivers<p.rounds := (Nat.div_lt_iff_lt_mul nd).mpr (j.isLt.trans_le (Nat.le_of_eq (Nat.mul_comm p.drivers p.rounds)))
theorem enumerate {p} (j : Batch p) (nd : 0<p.drivers) (f : Nat → Prop) :
    (∀ r : Fin p.rounds, r.val+1≤j.val/p.drivers → f (r.val+1)) ↔
    ∀ i, 1≤i → i≤j.val/p.drivers → f i := by
  constructor
  · intro h i pos hi
    have lim:=allRounds j nd
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    exact h ⟨k,by omega⟩ hi
  · intro h r hr;exact h _ (by omega) hr
def svc {p} (d : Input p) (s : Order p→Prop) :=
  total s d.serviceMean + d.serviceRisk*Real.sqrt (total s (fun r=>(d.serviceSD r)^2))
def arr {p} (d : Input p) (s : Order p→Prop) (sign : ℝ) :=
  sign*total s d.arrivalMean + d.arrivalRisk*Real.sqrt (total s (fun r=>(d.arrivalSD r)^2))
def trip {p} (d : Input p) (j : Batch p) := d.beta*Real.sqrt ((p.batchSize:ℝ)+1)/d.speed j
def util {p} (d : Input p) := ((∑ r,d.serviceMean r)+∑ j,trip d j)/((p.drivers:ℝ)*∑ r,d.arrivalMean r)
def horizon {p} (d : Input p) (x : Decision) (j : Batch p) (i : Nat) :=
  arr d (fun r=>(j.val+1-i*p.drivers)*p.batchSize < r.val+1 ∧ r.val+1≤j.val*p.batchSize+1) (-1)/x.share+
  svc d (fun r=>∃ b : Batch p,chain j i b.val ∧ batch b r)+total (fun b : Batch p=>chain j i b.val) (trip d)≤d.deadline
def rows {p} (d : Input p) (x : Decision) :=
  (∀ j : Batch p, arr d (fun r=>batch j r ∧ j.val*p.batchSize+1<r.val+1) 1/x.share+
    svc d (batch j)+trip d j≤d.deadline) ∧
  (∀ j : Batch p,∀ r : Fin p.rounds,r.val+1≤j.val/p.drivers→horizon d x j (r.val+1)) ∧
  x.share*util d ≤ 1-d.slack ∧ x.share*util d*x.wage ≥
    ((∑ h,d.opportunityMean h)+d.opportunityRisk*Real.sqrt p.drivers*d.opportunitySD)/p.drivers ∧
  0<x.share ∧ x.share≤1 ∧ 0<x.wage
def cost {p} (d : Input p) (x : Decision) :=
  (((∑ j,trip d j)+∑ h : Driver p,svc d (fun r=>∃ j,d.owner j=h ∧ batch j r))/
    ((p.drivers*p.rounds*p.batchSize:Nat):ℝ))*x.share*x.wage+(1-x.share)*d.outsideCost
theorem dayRows {p} (d : Input p) (x : Decision) (hd : (model p).accepts d) :
    rows d x ↔ (model p).feasible d x := by
  have hq := hd.2.2.1
  have nd := hd.1
  have serviceEq : svc d = service d := by funext s;unfold svc service;rw [roots]
  have arrEq : arr d = arrival d := by funext s m;unfold arr arrival;rw [roots]
  have tripEq : trip d=travel d := by funext j;unfold trip travel;rw [roots]
  have utilEq : util d=utilization d := by unfold util utilization;rw [tripEq]
  have eB (j : Batch p) : batch j = inBatch j := funext (fun r=>propext (indexedBatch j r hq))
  have eC (j : Batch p) (i : Nat) : (fun r=>∃ b : Batch p,chain j i b.val ∧ batch b r) = (fun r=>onChain j i (r.val/p.batchSize)) := funext (fun r=>propext (customerChain j i r hq))
  have enums (j : Batch p) := enumerate j nd (horizon d x j)
  unfold rows model
  simp_rw [enums]
  simp only [horizon]
  simp_rw [eC]
  simp only [eB,chainIff,
    Nat.add_lt_add_iff_right,Nat.add_le_add_iff_right,Nat.lt_succ_iff,serviceEq,arrEq,tripEq,utilEq,
    roots,mul_comm x.share]
  rfl
theorem costEq {p} (d : Input p) (x : Decision) (hq : 0<p.batchSize) :
    cost d x=(model p).value d x := by
  unfold cost model trip svc service travel
  simp only [roots,indexedBatch _ _ hq]
theorem uniqueOwner {α : Type} [Fintype α] (s : α → Prop) [DecidablePred s] :
    (∑ a : α, if s a then (1:Nat) else 0)=1 ↔ ∃! a,s a := by
  rw [Finset.sum_boole]
  change (Finset.univ.filter s).card=1 ↔ _
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a,h⟩
    have eqn (b : α) : s b ↔ b=a := by
      classical
      calc s b ↔ b ∈ Finset.univ.filter s := by simp
           _ ↔ b=a := by rw [h];simp
    exact ⟨a,(eqn a).mpr rfl,fun b hb=>(eqn b).mp hb⟩
  · rintro ⟨a,ha,h⟩
    refine ⟨a,?_⟩
    ext b
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨h b,fun e=>e ▸ ha⟩
theorem squareInput (v s : ℝ) (hv : 0≤v) :
    (0≤s ∧ s*s=v) ↔ s=Real.sqrt v := by
  constructor
  · rintro ⟨hs,e⟩
    exact ((Real.sqrt_eq_iff_sq_eq hv hs).mpr (by simpa [pow_two] using e)).symm
  · rintro rfl;exact ⟨Real.sqrt_nonneg _,by simpa [pow_two] using Real.sq_sqrt hv⟩
def inputRows {p} (d : Input p) :=
  0<p.drivers ∧ 0<p.rounds ∧ 0<p.batchSize ∧
  (∀ h : Driver p,∀ t : Fin p.rounds,
    (∑ j : Batch p,if j.val/p.drivers=t.val ∧ d.owner j=h then (1:Nat) else 0)=1) ∧
  (∀ j,0<d.speed j) ∧ (∀ r,0<d.arrivalMean r ∧ 0≤d.arrivalSD r ∧ 0≤d.serviceMean r ∧ 0≤d.serviceSD r) ∧
  (∀ h k : Driver p,h.val≤k.val → d.opportunityMean h≤d.opportunityMean k) ∧
  0≤d.beta ∧ 0<d.deadline ∧ 0<d.slack ∧ d.slack<1 ∧ 0≤d.outsideCost ∧
  0≤d.arrivalRisk ∧ 0≤d.serviceRisk ∧ 0≤d.opportunityRisk ∧ 0≤d.opportunitySD
theorem acceptsIff {p} (d : Input p) : inputRows d ↔ (model p).accepts d := by
  unfold inputRows model
  simp only [uniqueOwner]
def candidate (p : Parameter) : ModelJudge.Model (Input p) (Plan p) ℝ where
  Raw := fun _=>Decision
  accepts := inputRows
  feasible := rows
  observe := fun _ x=>x
  value := cost
  sense := .min
theorem wholeCertificate (p : Parameter) : ModelJudge.Equivalent (model p) (candidate p) := by
  apply NativeTransfer.ofPlanPredicates (model p) (candidate p) (fun _ x=>x) (fun _ x=>x) rfl (fun d=>(acceptsIff d).symm)
  · intro d hd x hx
    exact ⟨(dayRows d x hd).mpr hx,rfl,costEq d x hd.2.2.1⟩
  · intro d hd x hx
    have hs := (acceptsIff d).mp hd
    exact ⟨(dayRows d x hs).mp hx,rfl,(costEq d x hs.2.2.1).symm⟩
#print axioms wholeCertificate
#print axioms roots
#print axioms indexedBatch
#print axioms customerChain
#print axioms enumerate
#print axioms uniqueOwner
#print axioms squareInput
end
end NativeBatch
