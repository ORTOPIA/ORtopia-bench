import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open private bit pick dropOff leftEnd firstFrom firstTo secondFrom secondTo demand route sends receives picked delivered symmetricBound flows exchange loadAndTime from WholeReference
open scoped BigOperators
namespace TransferArcs
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7300000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}


def clean (d : Input p) (x : Plan p) : Plan p :=
  {x with takes := fun i j k => d.arc i j && x.takes i j k
          loadSlack := fun i j k => if d.arc i j then x.loadSlack i j k else 0
          timeSlack := fun i j k => if d.arc i j then x.timeSlack i j k else 0
          actualLink := fun i j k => if d.arc i (.inr j) then x.actualLink i j k else 0
          perceivedLink := fun i j k => if d.arc i (.inr j) then x.perceivedLink i j k else 0}
def canonical (d : Input p) (x : Plan p) : Prop :=
    (∀ i j k, d.arc i j = false → x.takes i j k = false ∧ x.loadSlack i j k = 0 ∧ x.timeSlack i j k = 0) ∧
    (∀ i j k, d.arc i (.inr j) = false → x.actualLink i j k = 0 ∧ x.perceivedLink i j k = 0)
theorem canon (d : Input p) (x : Plan p) : canonical d (clean d x) :=
  ⟨fun i j k h => by simp [clean,h],fun i j k h => by simp [clean,h]⟩
theorem undo (d : Input p) (x : Plan p) (h : canonical d x) : clean d x = x := by
  have t : (fun i j k => d.arc i j && x.takes i j k) = x.takes := by
    funext i j k
    cases a : d.arc i j
    · simp [(h.1 i j k a).1]
    · simp
  have u : (fun i j k => if d.arc i j then x.loadSlack i j k else 0) = x.loadSlack := by
    funext i j k; cases a : d.arc i j
    · simp [(h.1 i j k a).2.1]
    · simp
  have v : (fun i j k => if d.arc i j then x.timeSlack i j k else 0) = x.timeSlack := by
    funext i j k; cases a : d.arc i j
    · simp [(h.1 i j k a).2.2]
    · simp
  have r : (fun i j k => if d.arc i (.inr j) then x.actualLink i j k else 0) = x.actualLink := by
    funext i j k; cases a : d.arc i (.inr j)
    · simp [(h.2 i j k a).1]
    · simp
  have s : (fun i j k => if d.arc i (.inr j) then x.perceivedLink i j k else 0) = x.perceivedLink := by
    funext i j k; cases a : d.arc i (.inr j)
    · simp [(h.2 i j k a).2]
    · simp
  unfold clean
  rw [t,u,v,r,s]
theorem mark (b : Bool) : (if b then 1 else 0 : ℝ) = bit b := rfl
theorem arrow (d : Input p) (x : Plan p) (k : K p) (i j : N p) :
    (if d.arc i j = true ∧ x.takes i j k = true then 1 else 0 : ℝ) = route (clean d x) i j k := by
  simp [route,bit,clean]
theorem selected (d : Input p) (x : Plan p) (k : K p) (i j : N p) (a : ℝ) :
    (if d.arc i j = true ∧ x.takes i j k = true then max a 0 else 0) =
      max 0 a * route (clean d x) i j k := by
  rw [←arrow,max_comm]
  split <;> simp
theorem cost (d : Input p) (x : Plan p) :
    (submitted p).value d x = (model p).value d (clean d x) := by
  have aux (k : K p) (i j : N p) :
      (if d.arc i j then d.cost i j k * bit (x.takes i j k) else 0) =
        d.cost i j k * route (clean d x) i j k := by
    cases a : d.arc i j <;> simp [route,bit,clean,a]
  dsimp only [submitted,model]
  simp only [mark,aux]
theorem collect (d : Input p) (j : N p) :
    (∑ r : I p, if j = .inr (r,false) ∨ j = .inr (r,true) then d.people r else 0) =
      demand d j := by
  rcases j with a|⟨r,b⟩
  · simp [demand]
  · cases b <;> simp [demand]
theorem fromA (i : N p) :
    (i = .inl 0 ∨ ∃ r, i = .inr (r,false)) ↔ firstFrom i = true := by
  rcases i with a|⟨r,b⟩
  · simp [firstFrom]
  · cases b <;> simp [firstFrom]
theorem exclus (i : N p) : secondFrom i = true → ¬firstFrom i = true := by
  rcases i with a|⟨r,b⟩
  · simp [firstFrom,secondFrom]; rintro rfl; decide
  · cases b <;> simp [firstFrom,secondFrom]
theorem byType (d : Input p) (ok : (model p).accepts d) (x : Plan p) (r : I p) (k : K p) :
    (∑ j : N p, if firstTo j then route (clean d x) (pick r) j k else 0) -
    (∑ j : N p, if secondTo j then route (clean d x) (dropOff r) j k else 0) =
    (∑ j, route (clean d x) (pick r) j k) - ∑ j, route (clean d x) (dropOff r) j k := by
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro j _
    cases a : d.arc (pick r) j
    · simp [route,bit,clean,a]
    · rcases (ok.2.2.2.1 _ _ a).2 with h|h
      · rw [if_pos h.2]
      · simp [pick,secondFrom] at h
  · refine Finset.sum_congr rfl ?_
    intro j _
    cases a : d.arc (dropOff r) j
    · simp [route,bit,clean,a]
    · rcases (ok.2.2.2.1 _ _ a).2 with h|h
      · simp [dropOff,firstFrom] at h
      · rw [if_pos h.2]
theorem constraints (d : Input p) (ok : (model p).accepts d) (x : Plan p) :
    (submitted p).feasible d x ↔ (model p).feasible d (clean d x) := by
  have div (u : ℝ) : 1/d.bigM * u = u/d.bigM := by rw [div_mul_eq_mul_div,one_mul]
  dsimp only [submitted,model]
  simp only [arrow,selected,mark,collect,fromA,div,ge_iff_le,abs_le]
  constructor
  · rintro ⟨all,op,pass,unified,one,paths,cap,windows,timing,strong,uv,switch,cut,ready,limit,
      load,crowd,feel,start,link,ride⟩
    refine ⟨⟨one,?_,fun i k => strong k i⟩,⟨?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,canon d x⟩
    · intro k
      obtain ⟨a,b,c,e,f⟩ := paths k
      exact ⟨(cap k).1,(cap k).2.1,a,b,c,e,fun i => (f i).symm⟩
    · intro r k
      refine ⟨?_,(uv k r).1,(ready k r).2,(ready k r).1⟩
      rw [byType d ok x r k]
      exact (uv k r).2
    · intro k
      obtain ⟨a,b,c,e⟩ := switch k
      exact ⟨a,b,c,e,(op k).1,(op k).2,(cut k).2.1,(cut k).1,(cut k).2.2,limit k⟩
    · intro i k
      obtain ⟨a,b,c,e,f,g⟩ := all k i
      obtain ⟨u,v,w,z⟩ := crowd k i
      exact ⟨c,e,f,u,v,w,g,z,a,(windows k i).1,(windows k i).2,b⟩
    · exact fun k => ⟨(cap k).2.2.1,(cap k).2.2.2,start k⟩
    · intro i j k h
      simp only [clean,h,route,if_true,Bool.true_and]
      obtain ⟨a,b⟩ := load k i j h
      exact ⟨timing k i j h,b,fun u => by rwa [if_pos u] at a,
        fun u => by rwa [if_neg (exclus i u)] at a,(feel k i j h).2,(feel k i j h).1⟩
    · exact fun r => ⟨(pass r).1,(pass r).2,(ride r).2.2,(ride r).1⟩
    · intro j
      refine ⟨(unified j).1,(unified j).2,?_⟩
      intro i k h
      simp only [clean,h,route,if_true,Bool.true_and]
      obtain ⟨a,b,c,e⟩ := link j k i h
      exact ⟨c,e,a,b⟩
  · rintro ⟨⟨one,paths,strong⟩,⟨uv,cut⟩,⟨all,cap,a,ride,link⟩,_⟩
    have win (i : N p) (k : K p) := (all i k).2.2.2.2.2.2.2.2
    have crowd (i : N p) (k : K p) := (all i k).2.2.2
    have time (k : K p) := (cut k).2.2.2.2
    have act (i j : N p) (k : K p) (h : d.arc i j = true) := a i j k h
    simp only [clean,route] at act
    refine ⟨?_,fun k => ⟨(time k).1,(time k).2.1⟩,fun r => ⟨(ride r).1,(ride r).2.1⟩,
      fun j => ⟨(link j).1,(link j).2.1⟩,one,?_,?_,fun k i => ⟨(win i k).2.1,(win i k).2.2.1⟩,
      ?_,fun k i => strong i k,?_,?_,?_,fun k r => ⟨(uv r k).2.2.2,(uv r k).2.2.1⟩,
      fun k => (time k).2.2.2.2.2,?_,?_,?_,fun k => (cap k).2.2,?_,
      fun r => ⟨(ride r).2.2.2,(ride r).2.1,(ride r).2.2.1⟩⟩
    · intro k i
      exact ⟨(win i k).1,(win i k).2.2.2,(all i k).1,(all i k).2.1,(all i k).2.2.1,
        (crowd i k).2.2.2.1⟩
    · intro k
      obtain ⟨_,_,a,b,c,e,f⟩ := paths k
      exact ⟨a,b,c,e,fun j => (f j).symm⟩
    · exact fun k => ⟨(paths k).1,(paths k).2.1,(cap k).1,(cap k).2.1⟩
    · intro k i j h
      simpa only [h,if_true,Bool.true_and] using (act i j k h).1
    · intro k r
      have e := (uv r k).1
      rw [byType d ok x r k] at e
      exact ⟨(uv r k).2.1,e⟩
    · intro k
      exact ⟨(cut k).1,(cut k).2.1,(cut k).2.2.1,(cut k).2.2.2.1⟩
    · intro k
      exact ⟨(time k).2.2.2.1,(time k).2.2.1,(time k).2.2.2.2.1⟩
    · intro k i j h
      have z := act i j k h
      simp only [h,if_true,Bool.true_and] at z
      refine ⟨?_,z.2.1⟩
      split
      · exact z.2.2.1 (by assumption)
      · exact z.2.2.2.1 (((ok.2.2.2.1 i j h).2.resolve_left (fun t => by exact (by assumption : ¬firstFrom i = true) t.1)).1)
    · intro k i
      exact ⟨(crowd i k).1,(crowd i k).2.1,(crowd i k).2.2.1,(crowd i k).2.2.2.2.1⟩
    · intro k i j h
      have z := act i j k h
      simp only [h,if_true,Bool.true_and] at z
      exact ⟨z.2.2.2.2.2,z.2.2.2.2.1⟩
    · intro j k i h
      have z := (link j).2.2 i k h
      simp only [clean,h,route,if_true,Bool.true_and] at z
      exact ⟨z.2.2.1,z.2.2.2,z.1,z.2.1⟩
abbrev refGraph (p : Parameter) := model p
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {submitted p with observe := fun d x => clean d x}
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · intro d ok x hx
    have e := undo d x hx.2.2.2
    refine ⟨x,(constraints d ok x).mpr ?_,e,?_⟩
    · rwa [e]
    · change (submitted p).value d x = (model p).value d x
      rw [cost,e]
  · intro d ok x hx
    exact ⟨clean d x,(constraints d ok x).mp hx,rfl,(cost d x).symm⟩

theorem allSum {α β : Type} (P : α ⊕ β → Prop) :
    (∀ x, P x) ↔ (∀ i, P (.inl i)) ∧ (∀ j, P (.inr j)) := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩
  · rintro ⟨l,r⟩ (i|j)
    · exact l i
    · exact r j
theorem slotLast : (3 : Fin 4).val = 3 := rfl

theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  let p : Parameter := ⟨1,1⟩
  let d : Input p := ⟨fun i j => Sum.elim (fun a => Sum.elim (fun _ => false)
      (fun b => decide (a.val = if b.2 then 2 else 0)) j)
      (fun b => Sum.elim (fun a => decide (a.val = if b.2 then 3 else 1)) (fun _ => false) j) i, fun _ _ => 0, fun _ _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, 0, 0, 0, 1⟩
  let x : Plan p := ⟨fun _ _ _ => true, fun _ _ => false, fun _ _ => false, fun _ => false, fun _ => false, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ => 0, fun _ _ => false, fun _ _ => 1⟩
  refine candOnly (a:=model p) (b:=submitted p) d x ?_ ?_ ?_ (h p)
  · dsimp only [model]
    norm_num [leftEnd,firstFrom,firstTo,secondFrom,secondTo,N,K,C,I,d,p,allSum,Prod.forall,
      Fin.forall_fin_succ,Fin.val_succ,Fin.val_zero,Bool.forall_bool,Sum.elim]
    all_goals decide
  · dsimp only [p,d,x,submitted]
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,Fin.sum_univ_zero]
    norm_num [slotLast,allSum,Prod.forall,Fin.forall_fin_succ,Fin.val_succ,Fin.val_zero,Bool.forall_bool,Sum.elim]
  · rintro ⟨y,hy,hp,_⟩
    change y = x at hp
    subst y
    have e := (hy.2.2.2.1 (.inl 0) (.inl 0) 0 (by rfl)).1
    cases e
end
end TransferArcs
#print axioms TransferArcs.canon
#print axioms TransferArcs.undo
#print axioms TransferArcs.cost
#print axioms TransferArcs.byType
#print axioms TransferArcs.collect
#print axioms TransferArcs.constraints
#print axioms TransferArcs.operational
#print axioms TransferArcs.separation
