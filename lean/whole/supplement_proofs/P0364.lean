import WholeReference
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

open scoped BigOperators
open WholeReference
namespace Supplemental
noncomputable section
abbrev p : Parameter := ⟨2,4,1,1,1⟩
def edge (v : Node p) : Edge p := ⟨v.val,by have h:=v.isLt;change v.val<2 at h;change v.val<4;omega⟩
def src (e : Edge p) : Node p := ⟨e.val%2,Nat.mod_lt _ (by decide)⟩
def dst (e : Edge p) : Node p := if src e=0 then 1 else 0
def d : Input p where
  src := src
  dst := dst
  length := fun _=>1
  lanes := fun _=>1
  travel := fun _=>1
  capacity := fun _=>1
  green := fun e=>⟨e.val,e.isLt⟩
  group := fun _=>0
  position := fun v=>(v.val,0)
  neighbors := 0
  controlInterval := 1
  minGreen := 0
  maxGreen := 1
  periodic := 1
  yellow := 0
  red := 0
  baseRate := 1
  multiplier := fun _=>1
  route := fun u v=>if u=v then [] else [edge u]
  journeys := fun _ _=>[]
  draws := fun _ _ _=>0
theorem distance (r : RoadList p) (a : ℝ) : (r.map d.length).foldl (·+·) a=a+r.length := by
  induction r generalizing a with
  | nil => simp
  | cons hd tl ih => change (tl.map d.length).foldl (·+·) (a+1)=a+((hd::tl).length:ℝ);rw [ih];simp [List.length_cons];ring
theorem routes (u v : Node p) (h : u≠v) : links d u v (d.route u v) ∧ shortest d (d.route u v) := by
  have link : links d u v [edge u] := by fin_cases u <;> fin_cases v <;> first | exact False.elim (h rfl) | exact ⟨rfl,rfl⟩
  have route : d.route u v=[edge u] := if_neg h
  rw [route];refine ⟨link,u,v,h,link,?_⟩
  intro l hl
  cases l with
  | nil => exact False.elim (h hl)
  | cons a l => simp [lengthOf,distance];change (1:ℝ)≤1+l.length;linarith [Nat.cast_nonneg (α:=ℝ) l.length]
theorem certificate : (model p).accepts d ∧ ¬ (0<d.minGreen) := by
  constructor
  · refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,by norm_num [d],fun _=>by norm_num [d],routes,?_,?_,?_⟩
    · intro a;fin_cases a;decide
    · intro v ph;fin_cases v <;> fin_cases ph <;> decide
    · intro e;exact ⟨by norm_num [d],(by decide : 0<1),(by decide : 0<1),(by decide : 0<1)⟩
    · intro ep t r h;simp [d] at h
    · intro ep t
      unfold demandMass
      apply Finset.prod_pos
      intro i _
      simp only [d,List.filter_nil,List.length_nil,pow_zero,one_mul,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
      exact Real.exp_pos _
    · intro _ _ _;exact ⟨le_rfl,by norm_num [d]⟩
  · decide
#print axioms certificate
end
end Supplemental
