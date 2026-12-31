import Submission
import PlanGraph
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
namespace BerthIndex
open WholeReference PlanGraph Classical
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 7000
variable {p : Parameter}

-- The draft names the first crane-use period 1, while the public table starts
-- at 0. Rotate the unused entry back through zero, preserving the whole table.
def old (n k : ℕ) := if k=0 then n else if k ≤ n then k-1 else k
def newIdx (n k : ℕ) := if k=n then 0 else if k<n then k+1 else k

theorem inverse (n k : ℕ) : old n (newIdx n k) = k ∧ newIdx n (old n k) = k := by
  unfold old newIdx
  constructor <;> split_ifs <;> first | contradiction | omega

def index (f : ℕ → ℕ → ℕ) (d : Input p) : Input p :=
  {d with upper := fun i j k => d.upper i j (f (d.duration i j) k),
          lower := fun i j k => d.lower i j (f (d.duration i j) k)}

theorem roundTrip (d : Input p) :
    index newIdx (index old d) = d ∧ index old (index newIdx d) = d := by
  simp only [index,(inverse _ _).1,(inverse _ _).2]
  simp

def craneSum (d : Input p) (x : Plan p) (w : Stage p) (t : Period p)
    (a : (i : Ship p) → Pattern i → Nat → Nat) :=
  ∑ i, if (x.start i w).val ≤ t.val ∧ t.val - (x.start i w).val+1 ≤ d.duration i (x.pattern i w)
    then a i (x.pattern i w) (old (d.duration i (x.pattern i w)) (t.val-(x.start i w).val+1)) else 0

theorem crane (d : Input p) (x : Plan p) (w : Stage p) (t : Period p)
    (a : (i : Ship p) → Pattern i → Nat → Nat) : craneSum d x w t a = cranes d x w t a := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [present,start,finish,decide_eq_true_eq]
  split_ifs with h k k
  · rw [old,if_neg (by omega),if_pos h.2,Nat.add_sub_cancel]
  · omega
  · omega
  · rfl

theorem berth (d : Input p) (x : Plan p) (w : Stage p) (t : Period p) (b : Berth p) :
    (∑ i, if x.berth i = b ∧ (x.start i w).val ≤ t.val ∧ t.val+1 ≤ finish d x i w then 1 else 0 : ℕ) =
    (∑ i, if x.berth i = b ∧ present d x i w t = true then 1 else 0 : ℕ) := by
  simp [present,start]

theorem balance (a b g : ℕ) :
    (-(g:ℤ) ≤ (a:ℤ)-b ∧ (a:ℤ)-b ≤ g) ↔ (a ≤ b+g ∧ b ≤ a+g) := by omega

theorem same (d : Input p) (x : Plan p) :
    (submitted p).feasible (index old d) x ↔ feasible d x := by
  have sums := crane (p:=p) d x
  unfold craneSum at sums
  dsimp only [submitted,index]
  simp only [sums,balance,ge_iff_le,Nat.cast_sum]
  constructor
  · rintro ⟨_,bounds,last,arr,ber,cap,ded,yd,el,del,branch,use,share,lim⟩
    refine ⟨fun i w => (bounds i w).2,fun i => ⟨(bounds i none).1,last i⟩,
      arr,?_,cap,ded,yd,?_,del,?_,lim⟩
    · intro w t b
      rw [← berth]
      exact ber w b t
    · intro i
      obtain ⟨a,b,c,e⟩ := el i
      exact ⟨a,c,b,e⟩
    · intro i s
      have r := use i s
      rw [add_comm] at r
      exact ⟨(branch i s).1,(branch i s).2,r.2.2.2,r.1,r.2.1,r.2.2.1,share i s⟩
  · rintro ⟨finish,base,arr,ber,cap,ded,yd,el,del,yr,lim⟩
    refine ⟨fun i => by simp,?_,fun i => (base i).2,arr,?_,cap,ded,yd,?_,del,?_,?_,?_,lim⟩
    · intro i w
      refine ⟨?_,finish i w⟩
      cases w with
      | none => exact (base i).1
      | some s => exact le_trans (le_max_left _ _) (arr i s)
    · intro w b t
      have h := ber w t b
      rw [← berth] at h
      exact h
    · intro i
      obtain ⟨a,c,b,e⟩ := el i
      exact ⟨a,b,c,e⟩
    · intro i s
      exact ⟨(yr i s).1,(yr i s).2.1⟩
    · intro i s
      obtain ⟨_,_,a,b,c,e,_⟩ := yr i s
      rw [add_comm] at e
      exact ⟨b,c,e,a⟩
    · intro i s
      exact (yr i s).2.2.2.2.2.2

abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) where
  Raw := fun _ => Plan p
  accepts := fun d => (submitted p).accepts (index old d)
  feasible := fun d => (submitted p).feasible (index old d)
  observe := fun d => (submitted p).observe (index old d)
  value := fun d => (submitted p).value (index old d)
  sense := (submitted p).sense

theorem value (d : Input p) (x : Plan p) :
    (submitted p).value (index old d) x = (model p).value d x := rfl

theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d _ x h
    exact ⟨x,(same d x).mpr h,rfl,value d x⟩
  · intro d _ x h
    exact ⟨x,(same d x).mp h,rfl,(value d x).symm⟩

theorem separation : ¬∀ p, Equivalent (model p) (submitted p) := by
  intro hyp
  let q : Parameter := ⟨1,1,1,1,fun _ => 1⟩
  let d : Input q := ⟨fun _ _ => 1,fun _ _ k => if k=0 then 2 else 1,fun _ _ _ => 0,
    fun _ => 1,fun _ => 1,fun _ => 1,fun _ => 1,fun _ _ => 1,1,2,fun _ => 1,
    1,fun _ => 0,1,10,fun _ _ => 0,fun _ _ => 0,fun _ => 1,
    fun _ => 1,fun _ => 1,1,1,1,1,1⟩
  let x : Plan q := ⟨fun _ => 0,fun _ _ => ⟨0,Nat.zero_lt_succ 0⟩,fun _ _ => 0,fun _ => 0,
      fun _ => 0,fun _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => 0,fun _ _ => false⟩
  refine candOnly (a:=model q) (b:=submitted q) d x ?_ ?_ ?_ (hyp q)
  · norm_num [model,q,d,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · dsimp only [submitted,q,d,x]
    norm_num [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
  · rintro ⟨y,hy,he,_⟩
    change y=x at he
    subst y
    have bad := (hy.2.2.2.2.1 none 0).1
    norm_num [cranes,present,finish,start,q,d,x,Fin.sum_univ_succ,Fin.sum_univ_zero] at bad
end
end BerthIndex
#print axioms BerthIndex.inverse
#print axioms BerthIndex.roundTrip
#print axioms BerthIndex.crane
#print axioms BerthIndex.berth
#print axioms BerthIndex.balance
#print axioms BerthIndex.same
#print axioms BerthIndex.value
#print axioms BerthIndex.operational
#print axioms BerthIndex.separation
