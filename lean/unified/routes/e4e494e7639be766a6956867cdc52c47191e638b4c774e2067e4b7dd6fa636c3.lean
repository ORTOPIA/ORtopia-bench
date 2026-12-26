import Proof
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
noncomputable section
open Classical
open scoped BigOperators
attribute [local instance] Classical.propDecidable
namespace R14
open WholeReference Reload
abbrev p : Parameter := ⟨1,2⟩
def home : Point := (0,0)
def d : Input p where
  home := fun _ => home
  radius := fun _ => 2
  siteRadius := fun _ => 2
  window := fun _ => (0,2)
  park := fun _ => (0,1)
  service := fun _ => 1
  quantity := fun _ => 1
  fleet := 1
  capacity := 1
  speed := 1
  fixedCost := fun _ => 1
  distance := fun _ _ => 0
  rate := fun _ _ => 1
  weights := fun _ => 1
def rad (k : Locker p) : ℝ := if k.val=0 then 2 else 1
def x : Plan p := ⟨fun _ => home,fun k => if k.val=0 then some ⟨[(some home,0)],1⟩ else none⟩
theorem ok : (gold p).accepts d := by
  norm_num [gold,model,d,oneTask]
theorem witness : (gold p).feasible d x := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · norm_num [assignment,d,x,sites,home,p,Customer,Fin.forall_fin_one,Fin.sum_univ_one,squared]
  · intro b _
    have eq : (sites b).card = 1 := by
      simp [sites,p,Customer,show (Finset.univ : Finset (Fin 1)) = {0} by decide]
    rw [eq]
    norm_num [sites,d,x,home,scatter,p,Customer,Fin.sum_univ_one,squared,
      show (Finset.univ : Finset (Fin 1)) = {0} by decide]
    all_goals positivity
  · rw [Fin.sum_univ_two]
    norm_num [d,x,p,Locker]
  · intro k r hr
    simp [x] at hr
    obtain ⟨_,rfl⟩ := hr
    norm_num [walk,d,sites,x,p,Customer,home]
  · simp [sites,x,p,Customer,Locker,Fin.sum_univ_two,visitCount,Fin.forall_fin_one,Fin.exists_fin_one]
theorem noAssignment (a : Allocation p) : ¬ rawCentres rad d a :=
  splitCase (p:=p) (r:=rad) (d:=d) (j:=0) (k:=1) (by norm_num [d,rad,p,Locker]) a
theorem clientGap : ¬ PlanGraph.Equivalent (gold p) (clientModel (p:=p) rad) := by
  intro he
  obtain ⟨y,hy,_,_⟩ := (he.2 d ok x _).mp ⟨x,witness,rfl,rfl⟩
  exact noAssignment y.locations hy.1.1
theorem literalOK : (submitted p).feasible d x := by
  have getOne (a b : Place × ℝ) (l : List (Place × ℝ)) :
      (a::b::l).get ⟨1,by simp⟩ = b := rfl
  have getTwo (a b c : Place × ℝ) (l : List (Place × ℝ)) :
      (a::b::c::l).get ⟨2,by simp⟩ = c := rfl
  have cent : ∀ b : Allocation p,
      (∀ i, (∑ j, if b j = b i then (d.home j).1 - (b i).1 else 0) = 0 ∧
              (∑ j, if b j = b i then (d.home j).2 - (b i).2 else 0) = 0) → b = x.locations := by
    intro b h
    funext i
    have he := h i
    rw [Subsingleton.elim i 0] at he ⊢
    norm_num [p,Customer,Fin.sum_univ_one,d,home] at he
    exact Prod.ext he.1 he.2
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [p,Customer,x,d,home,Fin.sum_univ_one,Fin.forall_fin_one]
  · intro b h
    have e := cent b (fun i => ⟨(h i).1,(h i).2.1⟩)
    rw [e]
    exact ⟨le_rfl,fun _ => le_rfl⟩
  · rw [Fin.sum_univ_two]
    norm_num [p,Locker,x,d]
  · intro k r h
    simp [x] at h
    obtain ⟨_,rfl⟩ := h
    norm_num [p,Locker,Customer,x,home,Fin.forall_fin_succ,Fin.exists_fin_one,
      show (Finset.univ : Finset (Fin 1)) = {0} by decide]
    intro i
    fin_cases i <;> norm_num [getOne,getTwo,Route.visits,Route.finish,home,List.get]
  · intro i
    rw [Fin.sum_univ_two]
    norm_num [p,x,home,Option.elim,Fin.sum_univ_succ]
    change (Finset.univ.filter (fun i : Fin 3 => (([(none,0),(some home,0),(none,1)] : List (Place × ℝ)).get i).1 = some home)).card = 1
    rw [show (Finset.univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp [Finset.filter_insert,Finset.filter_singleton,home,getOne,getTwo,List.get]
  · intro k r i j h
    have g := h.1
    simp [x] at g
    obtain ⟨_,rfl⟩ := g
    fin_cases i <;> fin_cases j <;> norm_num [getOne,getTwo,Route.visits,Route.finish,List.get,p,x,home,d,Option.elim,Fin.sum_univ_succ,Fin.forall_fin_succ] at h ⊢
    change (∑ i : Fin 3, if 0 < i.val ∧ i.val < 2 then
      Option.elim (([(none,0),(some home,0),(none,1)] : List (Place × ℝ)).get i).1 0 (fun _ => (1:ℝ)) else 0) ≤ 1
    rw [Fin.sum_univ_three]
    norm_num [getOne,getTwo,List.get,home,Option.elim]
  · intro k r i j h
    have g := h.1
    simp [x] at g
    obtain ⟨_,rfl⟩ := g
    fin_cases i <;> fin_cases j <;> norm_num [getOne,getTwo,Route.visits,Route.finish,List.get,p,x,home,d,Option.elim,Fin.forall_fin_succ] at h ⊢
theorem typedGap : (gold p).accepts d ∧
    (∃ u,(submitted p).feasible d u) ∧ ¬∃ v,(clientModel (p:=p) rad).feasible d v := by
  refine ⟨ok,⟨x,literalOK⟩,?_⟩
  rintro ⟨y,h⟩
  exact noAssignment y.locations h.1.1
#print axioms R14.typedGap
#check R14.typedGap

end R14
end
#print axioms R14.clientGap
#check R14.clientGap

