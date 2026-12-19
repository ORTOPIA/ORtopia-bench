import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

open scoped BigOperators
open WholeReference
namespace Supplemental
noncomputable section
open BrownianQueue
abbrev p : BrownianQueue.Parameter := ⟨2,3,Unit,⊤⟩
def gen (k l : Fin 3) : ℝ := if k=l then -1 else if (k.val+1)%3=l.val then 1 else 0
def inv (k l : Fin 3) : ℝ := if k=l then 2/3 else if (k.val+1)%3=l.val then 1/3 else 0
def arrivals (i : Fin 2) (k : Fin 3) : ℝ :=
 if i=0 then (if k=0 then 4 else if k=1 then 2 else 3) else (if k=0 then 3 else if k=1 then 4 else 2)
def datum : BrownianQueue.Input p := {
 law:=0,noise:=fun _ _ _=>0,initial:=fun _=>0,pi:=fun _=>1/3,gen:=gen,inverse:=inv,
 arr:=arrivals,srv:=fun _ _=>6,abd:=fun _ _=>1,hatArr:=fun _ _=>0,hatSrv:=fun _ _=>0,
 arrN:=fun n i k=>((n:ℝ)+1)*arrivals i k,srvN:=fun _ _ _=>6,abdN:=fun _ _ _=>1,alpha:=1/2,charge:=1,power:=1 }
theorem cycle : ∀ k l:Fin 3, Relation.ReflTransGen (fun a b=>0<gen a b) k l := by
  have a : 0<gen 0 1 := by norm_num [gen,Fin.ext_iff]
  have b : 0<gen 1 2 := by norm_num [gen,Fin.ext_iff]
  have c : 0<gen 2 0 := by norm_num [gen,Fin.ext_iff]
  have ab : Relation.ReflTransGen (fun i j=>0<gen i j) 0 1 := .single a
  have bc : Relation.ReflTransGen (fun i j=>0<gen i j) 1 2 := .single b
  have ca : Relation.ReflTransGen (fun i j=>0<gen i j) 2 0 := .single c
  intro k l;fin_cases k <;> fin_cases l <;> first | exact .refl | exact ab | exact bc | exact ca | exact ab.tail b | exact bc.tail c | exact ca.tail a
theorem coefficientsOK : (∑ i,load datum i)=1 ∧
    (∀ k l : Fin 3,(∑ j:Fin 3,((1:ℝ)/3-gen k j)*inv j l)=(if k=l then 1 else 0)) ∧
    (∀ k:Fin 3,(∑ l:Fin 3,gen k l)=0 ∧ (∑ l:Fin 3,(1:ℝ)/3*gen l k)=0) := by
  constructor
  · norm_num [Fin.ext_iff,Fin.sum_univ_succ,load,avg,datum,p,arrivals]
  constructor
  · intro k l;fin_cases k <;> fin_cases l <;> norm_num [Fin.ext_iff,Fin.sum_univ_succ,gen,inv]
  · intro k;fin_cases k <;> simp only [Fin.sum_univ_succ] <;> norm_num [Fin.ext_iff,gen]
theorem asymmetric : cov datum 0 1=0 ∧ cov datum 1 0=-(2/3:ℝ) := by
  norm_num [Fin.ext_iff,cov,theta,load,avg,datum,p,gen,inv,arrivals,Fin.sum_univ_succ]
-- The covariance obstruction applies on every carrier, before a noise realization is chosen.
theorem certificate {p' : BrownianQueue.Parameter} (d : BrownianQueue.Input p') (i j : BrownianQueue.I p')
    (hij : cov d i j=0) (hji : cov d j i=-(2/3:ℝ)) : ¬(BrownianQueue.model p').accepts d := by
  intro h
  have sy:=(h.2.2.2.2.2).2.2.2.2.1 i j
  linarith
theorem rejected : ¬ (BrownianQueue.model p).accepts datum := certificate datum 0 1 asymmetric.1 asymmetric.2
#print axioms rejected
#print axioms cycle
#print axioms asymmetric
#print axioms coefficientsOK
#print axioms certificate
end
end Supplemental
