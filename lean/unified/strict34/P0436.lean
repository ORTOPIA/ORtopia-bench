import Proof
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 4800000
noncomputable section
open WholeReference
namespace Strict34
open private WholeReference.net WholeReference.flag from WholeReference

-- In period two a waiting time of one denotes an admissible child of
-- the root. As an absolute event date, one is strictly too early.
abbrev p : Parameter := ⟨1,0,0,1,1,2,fun _ => 0⟩
def d : Input p where
  tail := fun _ => 0
  head := fun _ => 0
  atGenerator := fun _ => 0
  atBattery := fun _ => 0
  activeDemand := fun _ _ => 1
  reactiveDemand := fun _ _ => 0
  resistance := 0
  reactance := 0
  thermal := 0
  minVoltage := fun _ => 1
  maxVoltage := fun _ => 1
  maxActive := fun _ => 1
  minReactive := 0
  maxReactive := 0
  rampDown := fun _ => -1
  rampUp := fun _ => 1
  energyCapacity := 0
  powerCapacity := 0
  initialEnergy := 0
  slope := 0
  intercept := 0
  step := fun _ => 1
  investCost := 0
  penalty := 1
  linearCost := 0
  quadraticCost := 0
  failed := fun _ => .inr 0
  recovery := fun _ => 1
  waitingMass := fun i => if i.val = 0 then 1 else 0
  scenarioMass := fun _ => 1
  bigM := 1
def y : Policy p where
  installed := 0
  dispatch := fun _ _ =>
    { Chrono.blank p with voltage := fun _ => 1, shortageP := fun _ => 1 }

lemma operating (h : History p) : refoperating d y h := by
  intro t _ _
  refine ⟨?_, fun e => Fin.elim0 e, ?_, fun b => Fin.elim0 b⟩
  · intro i
    norm_num [y,Chrono.blank,d,WholeReference.net,p,B,G,E,Fin.sum_univ_succ]
  · intro g
    cases h with
    | nil => norm_num [y,Chrono.blank,d,WholeReference.flag]
    | cons z rest =>
      rcases z with ⟨j,o⟩
      simp only [y,Chrono.blank,d,WholeReference.flag]
      split <;> norm_num

lemma accepted : (model p).accepts d := by
  refine ⟨by decide, ⟨rfl, ?_⟩, by norm_num [d], ?_, ?_, ?_, ?_, ?_, ?_,
    fun e => Fin.elim0 e, fun b => Fin.elim0 b,
    y, fun b => Fin.elim0 b, operating []⟩
  · intro a b
    obtain rfl := Subsingleton.elim a b
    exact Relation.ReflTransGen.refl
  · intro t
    simp only [d]
    split <;> norm_num
  · simp only [d,p,T,Fin.sum_univ_two]
    norm_num
  · intro o
    norm_num [d]
  · norm_num [p,d,O,Fin.sum_univ_succ]
  · intro g
    norm_num [d]
  · intro i
    norm_num [d]

def event : History p := [(1,0)]
theorem separate : ¬ ∀ q, PlanGraph.Equivalent (WholeReference.model q) (submitted q) := by
  have hy : (gold p).feasible d y :=
    ⟨fun b => Fin.elim0 b, fun h _ => operating h⟩
  have encoding := Chrono.encodeSame d y
  have hx := Chrono.toRows encoding accepted hy
  have good : Chrono.legal d event 2 := by
    refine ⟨⟨?_,le_rfl,le_rfl⟩,le_rfl,le_rfl⟩
    simp [event,p]
  have seen := encoding.2.2 event 2 good
  intro h
  obtain ⟨u,_,he,_⟩ := ((h p).2 d accepted _ _).mpr ⟨_,hx,rfl,rfl⟩
  change (model p).observe d u = Chrono.encode d y at he
  have absent : ((model p).observe d u).dispatch event 2 = none := by
    apply if_neg
    intro e
    exact Nat.lt_irrefl 1 e.1.2.1
  rw [he,seen] at absent
  contradiction

end Strict34
end
#print axioms Strict34.separate
