import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

theorem step {n : Nat} {f : Fin (n+1) → Fin (n+1) → Prop} :
    (∀ t u, t.val + 1 = u.val → f t u) ↔ (∀ t : Fin n, f t.castSucc t.succ) := by
  refine ⟨fun h t => h _ _ rfl,?_⟩
  intro h t u he
  let i : Fin n := ⟨t.val,by have := u.isLt; omega⟩
  have hu : i.succ = u := Fin.ext he
  rw [← hu]
  exact h i

theorem chosen {n : Nat} (z : Fin n → Bool) :
    ((∑ j, if z j then 1 else 0 : Nat) ≤ 1) ↔
    (∑ j, if z j then 1 else 0 : ℝ) ≤ 1 := by
  rw [← Nat.cast_le (α:=ℝ)]
  simp [Nat.cast_sum]
theorem count {n : Nat} (z : Fin n → Bool) (k : Nat) :
    (k = ∑ j, (j.val+1)*(if z j then 1 else 0)) ↔
    ((k:ℝ) = ∑ j, ((j.val:ℝ)+1)*(if z j then 1 else 0)) := by
  rw [← Nat.cast_inj (R:=ℝ)]
  simp [Nat.cast_sum]
theorem prod (a b : ℝ) : 1 / b * a = a / b := by rw [div_mul_eq_mul_div,one_mul]
variable {p : Parameter} (d : Input p) (x : Plan p)
def extra (t : T p) := (∑ i, (x.money i t - (d.existing i : ℝ) * x.relaxedSpend i t))/d.perPatient

theorem agree (v : T p → ℝ) :
    (submitted p).feasible d (x,v) ↔ (model p).feasible d x ∧ v = extra d x := by
  unfold submitted model
  have sd (a : ℝ) : d.step * a = a*d.step := mul_comm _ _
  have sdd (a : ℝ) : d.mu * d.step * a = d.mu * a * d.step := by
    rw [mul_assoc,mul_comm d.step,← mul_assoc]
  simp only [prod,chosen,count,sdd,sd,Nat.cast_add,Nat.cast_one]
  constructor
  · rintro ⟨fac,⟨en,eb⟩,iv,linkA,linkB,mo,bud,red,rs,lower,upper,pos,ini,ext,a,b,c,e,f,g⟩
    have hv : v = extra d x := funext ext
    subst v
    refine ⟨⟨⟨ini,pos,?_⟩,en,eb,bud,?_⟩,rfl⟩
    · exact step.mpr (fun t => ⟨a t,b t,c t,e t,f t,g t⟩)
    · intro i
      obtain ⟨h1,h2,h3,h4,h5⟩ := fac i
      refine ⟨h1,h3,h2,(iv i).1,(iv i).2,h5,h4,linkA i,linkB i,step.mpr (red i),?_⟩
      intro t
      obtain ⟨l,m,n⟩ := mo i t
      exact ⟨l,m,n,(rs i t).1,(rs i t).2,(lower i t).1,(lower i t).2,upper i t⟩
  · rintro ⟨⟨⟨ini,pos,dyn⟩,en,eb,bud,h⟩,rfl⟩
    have zs := step.mp dyn
    refine ⟨?_,⟨en,eb⟩,fun i => ⟨(h i).2.2.2.1,(h i).2.2.2.2.1⟩,
      fun i => (h i).2.2.2.2.2.2.2.1,fun i => (h i).2.2.2.2.2.2.2.2.1,
      ?_,bud,fun i => step.mp (h i).2.2.2.2.2.2.2.2.2.1,?_,?_,?_,pos,ini,fun _ => rfl,
      fun t => (zs t).1,fun t => (zs t).2.1,fun t => (zs t).2.2.1,
      fun t => (zs t).2.2.2.1,fun t => (zs t).2.2.2.2.1,fun t => (zs t).2.2.2.2.2⟩
    · intro i
      obtain ⟨a,b,c,_,_,f,g,_⟩ := h i
      exact ⟨a,c,b,g,f⟩
    · intro i t
      obtain ⟨a,b,c,_⟩ := (h i).2.2.2.2.2.2.2.2.2.2 t
      exact ⟨a,b,c⟩
    · intro i t
      obtain ⟨_,_,_,a,b,_⟩ := (h i).2.2.2.2.2.2.2.2.2.2 t
      exact ⟨a,b⟩
    · intro i t
      obtain ⟨_,_,_,_,_,a,b,_⟩ := (h i).2.2.2.2.2.2.2.2.2.2 t
      exact ⟨a,b⟩
    · exact fun i t => ((h i).2.2.2.2.2.2.2.2.2.2 t).2.2.2.2.2.2.2

theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := WholeReference.model p)
    (b := submitted p) rfl ?_ ?_
  · intro d _ x h
    exact ⟨(x,extra d x),(agree d x _).mpr ⟨h,rfl⟩,rfl,rfl⟩
  · intro d _ x h
    exact ⟨x.1,((agree d x.1 x.2).mp h).1,rfl,rfl⟩

#print axioms verified
