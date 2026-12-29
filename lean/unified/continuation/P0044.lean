import Predicates
import PlanGraph
import Mathlib.Tactic.NormNum
open WholeReference
open scoped BigOperators
noncomputable section

theorem binary (b : Bool) :
    (if b then (1:ℝ) else 0) = 0 ∨ (if b then (1:ℝ) else 0) = 1 := by
  cases b <;> simp
theorem limits (v g m z : ℝ)
    (h : v ≤ g+m*(1-z) ∧ v ≤ m*z ∧ -(m*z) ≤ v ∧ g-m*(1-z) ≤ v) :
    g ≤ m ∧ -m ≤ g := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  constructor <;> linarith
theorem rev (a b : ℝ) : a+b-1 = b-1+a := by ring

theorem agree (p : Parameter) (d : Input p) (x : Plan p) (hd : (model p).accepts d) :
    (model p).feasible d x ↔ (submitted p).feasible d x := by
  simp only [submitted,actual_constraint,sub16,sub19,sub22,sub28,sub31,zero_sub,rev,neg_mul]
  constructor
  · rintro ⟨ax,aw,ay,a,b,pb,s,e1,e2,u,f,w,y,g⟩
    have bd (k : K p) (i : U p) := limits (x.activeGamma k i) (x.gamma k i)
      d.bigM (if x.acquire i then 1 else 0) (g k i)
    exact ⟨fun _ => binary _,fun _ => binary _,fun _ _ => binary _,a,s,ax,aw,ay,
      fun k j => (f k j).1,fun k j => (w k j).1,fun k j => (y k j).1,b,pb,
      fun k j => (f k j).2.1,fun k j => (f k j).2.2.1,fun k j => (f k j).2.2.2,
      fun k j => (w k j).2.1,fun k j => (w k j).2.2.1,fun k j => (w k j).2.2.2,
      fun k j => (y k j).2.1,fun k j => (y k j).2.2.1,fun k j => (y k j).2.2.2,
      u,e1,e2,fun k i => (g k i).1,fun k i => (g k i).2.1,fun k i => (g k i).2.2.1,
      fun k i => (g k i).2.2.2,fun k i => (bd k i).1,fun k i => (bd k i).2⟩
  · rintro ⟨_,_,_,a,s,ax,aw,ay,f,w,y,b,pb,fa,fb,fc,wa,wb,wc,ya,yb,yc,u,e1,e2,ga,gb,gc,gd,_,_⟩
    exact ⟨ax,aw,ay,a,b,pb,s,e1,e2,u,
      fun k j => ⟨f k j,fa k j,fb k j,fc k j⟩,
      fun k j => ⟨w k j,wa k j,wb k j,wc k j⟩,
      fun k j => ⟨y k j,ya k j,yb k j,yc k j⟩,
      fun k i => ⟨ga k i,gb k i,gc k i,gd k i⟩⟩


theorem verified : ∀ p : WholeReference.Parameter,
    PlanGraph.Equivalent (WholeReference.model p) (submitted p) := by
  intro p
  refine PlanGraph.equivalentOfTransfers (a := WholeReference.model p)
    (b := submitted p) rfl ?_ ?_
  · intro d hd x h
    exact ⟨x,(agree p d x hd).mp h,rfl,rfl⟩
  · intro d hd x h
    exact ⟨x,(agree p d x hd).mpr h,rfl,rfl⟩

#print axioms verified
