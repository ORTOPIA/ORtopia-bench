namespace ActualTrip
open TransitReplay
abbrev par : GParam := ⟨fun _ => 1⟩
def rider : Request := ⟨0,⟨0,false⟩,⟨1,true⟩,0⟩
def d : GInput par := ⟨[0],fun _ => ⟨0,false⟩,[],[(0,⟨10,true⟩)],[rider],[],1,1,1,1,1,1,0,1,1,0,
        fun _ => 0,1,1,fun _ _ => 0,0,0,3/4,fun _ _ => 1/2,
        by norm_num, by simp, by norm_num [rider], by
          intro z m
          have h : m.val = 0 := by have hm : m.val < 1 := m.isLt; omega
          norm_num [h]⟩
def fake : World par := { initial d with now:=1, queue:=[], completions:=[(0,1)] }
def plan : GPlan par := fun _ _ => [initial d, fake]
theorem admitted : (gold par).accepts d := trivial
theorem noMoves {a b : Bool} {w : World par} {e : ℝ × Epoch × Option (Reposition par)}
    (hw : w ∈ plan a b) (he : e ∈ w.relocations) : False := by
  simp [plan] at hw
  rcases hw with rfl | rfl <;> exact List.not_mem_nil _ he
theorem accepted : (submitted par).feasible d plan := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [d]
  · intro a b
    refine ⟨by exact Nat.zero_lt_succ 1, ?_⟩
    intro i hi
    have hi' : i = ⟨0,by exact Nat.zero_lt_succ 1⟩ := Fin.ext hi
    subst i
    exact ⟨rfl,rfl⟩
  · intro a b i j hij
    have j2 : j.val < 2 := j.isLt
    change Fin 2 at i j
    have hi : i = 0 := Fin.ext (by change i.val = 0; omega)
    have hj : j = 1 := Fin.ext (by change j.val = 1; omega)
    subst i; subst j
    exact ⟨zero_le_one,le_rfl⟩
  · rintro a b i r ⟨⟨hi,_⟩,hr⟩
    change i.val+1 = 2 at hi
    have hi' : i = ⟨1,by exact Nat.lt_succ_self 1⟩ := Fin.ext (Nat.succ.inj hi)
    subst i
    simp only [d,List.mem_singleton] at hr
    subst r
    exact ⟨(0,1),List.mem_singleton_self _,rfl,zero_le_one⟩
  · exact fun a b w e he => (noMoves (a:=a) (b:=b) he.1 he.2).elim
  · exact fun a b w e he => (noMoves (a:=a) (b:=b) he.1 he.2).elim
  · exact fun a b w e _ he => (noMoves (a:=a) (b:=b) he.1.1 he.1.2).elim
  · exact fun a b w e _ _ he => (noMoves (a:=a) (b:=b) he.1.1.1 he.1.1.2).elim
  · exact fun a b w e he => (noMoves (a:=a) (b:=b) he.1 he.2).elim
theorem rideNone (b : Bool) :
    ride d b 0 (initial d).cars rider 0 rider.origin rider.dest 0 = none := by
  have h : road d 10 rider.origin.pos > d.radius := by norm_num [road,d,rider]
  unfold ride
  simp only [initial, show d.cars = [(0,⟨10,true⟩)] by rfl,
      List.map_cons,List.map_nil,List.filterMap_cons, if_pos h]
  <;> rfl
theorem dispatchNone (b : Bool) :
    dispatch d b 0 (initial d).cars rider 0 false = none := by
  unfold dispatch
  dsimp only
  rw [rideNone]
  rfl
theorem onlyStop (a b : Bool) (w : World par) (hw : step d a b (initial d) w) :
   w.halt = some (.unavailable 0) ∧ w.completions = [] := by
  have ev : nextEvent d (initial d) = some (0,Pending.queued 0) := by rfl
  simp only [step,ev] at hw
  have event : (moveTo d (initial d) 0).queue.get? 0 = some ⟨0,.enter rider⟩ := rfl
  obtain ⟨_,e,he,hw⟩ := hw
  rw [event] at he
  cases he
  let start := { initial d with queue:=[] }
  change relocate d b (assignRequest d a start rider false) w at hw
  have halted : assignRequest d a start rider false = {start with halt:=some (.unavailable 0)} := by
    have no : dispatch d a start.now start.cars rider (2*rider.root + if false then 1 else 0) false = none := dispatchNone a
    unfold assignRequest
    dsimp only
    rw [no] <;> rfl
  rw [halted] at hw
  unfold relocate at hw
  simp only [Option.isSome_some, Bool.true_or, if_true] at hw
  subst w
  exact ⟨rfl,rfl⟩
def reportsCompletion (r : List (World par)) : Prop :=
  ∃ w ∈ r, (0,(1:ℝ)) ∈ w.completions
theorem replayNoCompletion (a b : Bool) (r : List (World par))
    (hr : complete d a b (initial d) r) : ¬ reportsCompletion r := by
  intro h
  obtain ⟨w,hw,claim⟩ := h
  cases r with
  | nil => cases hw
  | cons v tail =>
    rw [complete] at hr
    obtain ⟨halt,empty⟩ := onlyStop _ _ _ hr.1
    cases tail with
    | nil =>
      simp only [List.mem_singleton] at hw
      subst w
      simp only [empty, List.not_mem_nil] at claim
    | cons z rest =>
      have cont := hr.2
      rw [complete] at cont
      have running := cont.1.1
      simp [halt] at running
theorem businessDifference : (gold par).accepts d ∧
    (∃ x, (submitted par).feasible d x ∧ ∀ a b, reportsCompletion ((submitted par).observe d x a b)) ∧
    (∀ y, (gold par).feasible d y → ∀ a b, ¬ reportsCompletion ((gold par).observe d y a b)) := by
  refine ⟨admitted, ⟨plan,accepted,?_⟩, ?_⟩
  · intro a b
    change reportsCompletion (plan a b)
    exact ⟨fake, by simp [plan], by simp [fake]⟩
  · exact fun y hy a b => replayNoCompletion a b _ (hy a b)
end ActualTrip
end
#print axioms ActualTrip.businessDifference
