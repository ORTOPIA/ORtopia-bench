import Reference
import NativeTransfer
open Contract Pilot
namespace NativeDNF
set_option autoImplicit false

-- K equals the cardinality of the rule axis. Its numeric representation is the sum of K ones.
def candidate (p : Parameter) : Form p where
  accepts := fun d => (∀ n, 0 ≤ d.weight n) ∧ (∀ n j, binary (d.present n j)) ∧ natValue d.limit
  positiveRule := fun d x => ∀ n, d.positive n=true → ∀ k j, x.hits n k + (1-d.present n j)*x.chosen k j ≤ 1
  negativeRule := fun d x => ∀ n, d.positive n=false → ∀ k, 1 ≤ x.hits n k+sum p.f (fun j => (1-d.present n j)*x.chosen k j)
  positiveLabel := fun d x => ∀ n, d.positive n=true → x.label n ≤ sum p.k (x.hits n)
  negativeLabel := fun d x => ∀ n, d.positive n=false → sum p.k (x.hits n) ≤ sum p.k (fun _ => 1)*x.label n
  cardinality := fun d x => ∀ k, sum p.f (fun j => x.chosen k j) ≤ d.limit
  strengthening := fun d x => ∀ n, d.positive n=false → ∀ k, 1-sum p.f (fun j => (1-d.present n j)*x.chosen k j) ≤ x.label n
  labelDomain := fun _ x => ∀ n, binary (x.label n)
  acceptDomain := fun _ x => ∀ n k, binary (x.hits n k)
  ruleDomain := fun _ x => ∀ k j, binary (x.chosen k j)
  extra := fun _ _ => True
  objective := fun d x => sum p.n (fun n => if d.positive n=true then d.weight n*x.label n else 0)
      + sum p.n (fun n => if d.positive n=false then d.weight n*(1-x.label n) else 0)
  sense := .max

theorem sameRows (p : Parameter) (d : Data p) (x : Decision p) :
  (asModel p (Reference.model p)).feasible d x ↔ (asModel p (candidate p)).feasible d x := by
  constructor
  · rintro ⟨pr,nr,pl,nl,card,st,l,a,r,ex⟩
    exact ⟨fun n h k j => pr n k j h,fun n h k => nr n k h,
      fun n h => (p.subLeZero _ _).mp (pl n h),fun n h => (p.zeroLeSub _ _).mp (nl n h),
      card,fun n h k => st n k h,l,a,r,ex⟩
  · rintro ⟨pr,nr,pl,nl,card,st,l,a,r,ex⟩
    exact ⟨fun n k j h => pr n h k j,fun n k h => nr n h k,
      fun n h => (p.subLeZero _ _).mpr (pl n h),fun n h => (p.zeroLeSub _ _).mpr (nl n h),
      card,fun n k h => st n h k,l,a,r,ex⟩

def countReference (p : Parameter) : Form p :=
  { Reference.model p with accepts := fun d => (Reference.model p).accepts d ∧ natValue d.limit }

theorem countDomainEquivalent (p : Parameter) :
    ModelJudge.Equivalent (asModel p (countReference p)) (asModel p (candidate p)) := by
  apply NativeTransfer.ofPlanPredicates (asModel p (countReference p)) (asModel p (candidate p)) (fun _ (x : Decision p) => x) (fun _ (x : Decision p) => x) rfl
  · intro d
    exact ⟨fun ⟨⟨w,b⟩,n⟩ => ⟨w,b,n⟩,fun ⟨w,b,n⟩ => ⟨⟨w,b⟩,n⟩⟩
  · intro d _ x h; exact ⟨(sameRows p d x).mp h,rfl,rfl⟩
  · intro d _ x h; exact ⟨(sameRows p d x).mpr h,rfl,rfl⟩

private theorem subNonpos (a b : Int) : a-b≤0 ↔ a≤b := by constructor <;> intro h <;> omega
private theorem nonnegSub (a b : Int) : 0≤a-b ↔ b≤a := by constructor <;> intro h <;> omega
private abbrev p : Parameter := ⟨integers,1,1,1,subNonpos,nonnegSub⟩
private def input : Data p := ⟨fun _ => 1,fun _ => true,fun _ _ => 1,-1⟩

private theorem countOnes (n : Nat) : sum n (fun _ => (1:Int)) = (n:Int) := by
  induction n with
  | zero => rfl
  | succ n ih => change sum n (fun _ => (1:Int)) + 1 = _; rw [ih]; omega

theorem unrestrictedDifferent :
    ¬ ModelJudge.Equivalent (asModel p (Reference.model p)) (asModel p (candidate p)) := by
  intro eqv
  have ok : (asModel p (Reference.model p)).accepts input :=
    ⟨fun _ => (by decide : (0:Int)≤1),fun _ _ => Or.inr rfl⟩
  obtain ⟨n,h⟩ := ((eqv.2.1 input).mp ok).2.2
  change (-1:Int) = sum n (fun _ => (1:Int)) at h
  rw [countOnes] at h
  omega

#print axioms countDomainEquivalent
#print axioms unrestrictedDifferent
end NativeDNF
