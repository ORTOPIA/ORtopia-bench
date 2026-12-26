open WholeReference
namespace Late80
abbrev p : GParam := ⟨1,1,2,1,1,fun _ => 1,fun _ => 1⟩
def data : GInput p where
  probability := fun _ => 1
  advanceCost := fun _ => 0
  liveCost := fun _ _ => 1
  shortageCost := fun _ => 1
  required := fun _ => 1
  baseAirport := fun _ => 0
  startAirport := fun _ _ => 0
  ready := fun _ _ => 2
  horizon := fun _ => 1
  copyOf := fun _ _ => 0
  origin := fun _ => 0
  dest := fun _ => 1
  scheduled := fun _ => 0
  departure := fun _ _ => 0
  arrival := fun _ _ => 1
  compatible := fun _ _ _ => false
  turn := fun _ _ _ _ => 0
  swapCost := fun _ _ => 0
  delayCost := fun _ _ => 0
  departureInSlot := fun _ _ _ => true
  arrivalInSlot := fun _ _ _ => false
  capacity := fun _ _ => 1

def ground (idle : Bool) : GPlan p where
  advanceCancel := fun _ => true
  liveCancel := fun _ _ => false
  route := fun _ _ => if idle then some [] else none
  shortage := fun _ _ => if idle then 0 else 1

theorem admitted : (gold p).accepts data := by
  refine ⟨fun _ => zero_lt_one,?_,fun _ _ => zero_lt_one,fun _ => zero_le_one,
     fun _ _ => ⟨le_rfl,zero_le_one⟩,fun _ _ _ _ => le_rfl⟩
  simp [data,p,S,Fin.sum_univ_one]

theorem flyNone : (gold p).feasible data (ground false) := by
  refine ⟨fun _ _ _ h => (by cases h),?_,?_,?_⟩
  · intro s f
    change (∑ a : Fin 1, (([].count f : Nat) : Int)) + 1 + 0 = 1
    simp
  · intro s o
    change (∑ a : Fin 1, (0 : Int)) ≤ 1
    simp
  · intro s b
    change (1 : Int) ≤ (∑ a : Fin 1, (0 : Int)) + 1
    simp

theorem idle : (submitted p).feasible data (ground true) := by
  simp only [submitted]
  norm_num [p,data,ground,Option.elim,Fin.sum_univ_one]
  intro _
  exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

theorem goldLower (x : GPlan p) (h : (gold p).feasible data x) :
    1 ≤ (gold p).value data x := by
  have noRoute : x.route = fun _ _ => none := by
    funext s a
    cases eq : x.route s a with
    | none => rfl
    | some cs =>
      have hc := (h.1 s a cs eq).2
      cases cs with
      | nil =>
        change (2 : ℝ) ≤ 1 at hc
        norm_num at hc
      | cons c cs =>
        have bad : false = true := hc.1
        cases bad
  cases x with
  | mk adv live routes short =>
    dsimp only at noRoute
    subst routes
    have bound := h.2.2.2 0 0
    change (1 : Int) ≤ (∑ a : Fin 1, (0 : Int)) + (short 0 0 : Int) at bound
    simp only [Finset.sum_const_zero,zero_add] at bound
    have b : (1 : ℝ) ≤ (short 0 0 : ℝ) := by exact_mod_cast bound
    simp only [gold,model]
    simp only [S,L,B,A,p,Fin.sum_univ_one]
    change (1 : ℝ) ≤ 0*((show Int from if adv 0 then 1 else 0) : ℝ) +
      1*(1*((show Int from if live 0 0 then 1 else 0):ℝ) + 0 + 1*(short 0 0:ℝ))
    split_ifs <;> norm_num <;> linarith

theorem zeroLower (x : GPlan p) : 0 ≤ (submitted p).value data x := by
  simp only [submitted]
  simp only [p,Fin.sum_univ_one]
  cases h : x.route 0 0 <;> simp [data,Option.elim,h] <;> split_ifs <;> positivity

theorem goldAttain : (gold p).value data (ground false) = 1 := by
  simp only [gold,model,S,L,B,A,p,Fin.sum_univ_one]
  change (0 : ℝ)*((1:Int):ℝ) + 1*(1*((0:Int):ℝ) + 0 + 1*((1:Nat):ℝ)) = 1
  norm_num

theorem subAttain : (submitted p).value data (ground true) = 0 := by
  simp only [submitted]
  norm_num [ground,data,p,Option.elim,Fin.sum_univ_one]
end Late80
open Late80
theorem effective :
    (gold p).accepts data ∧ data.horizon 0 < data.ready 0 0 ∧
    (gold p).sense = .min ∧ (submitted p).sense = .min ∧
    (∃ x, (gold p).feasible data x ∧ (gold p).value data x = 1) ∧
    (∀ x, (gold p).feasible data x → 1 ≤ (gold p).value data x) ∧
    (∃ x, (submitted p).feasible data x ∧ (submitted p).value data x = 0) ∧
    (∀ x, (submitted p).feasible data x → 0 ≤ (submitted p).value data x) :=
  ⟨admitted,by norm_num [data],rfl,rfl,⟨ground false,flyNone,goldAttain⟩,goldLower,
    ⟨ground true,idle,subAttain⟩,fun x _ => zeroLower x⟩
open WholeReference
namespace FlightCosts
private theorem sumIndex {X : Type} (f : X → ℝ) (cs : List X) :
    (cs.map f).sum = ∑ i : Fin cs.length, f (cs.get i) := by
  induction cs with
  | nil => simp
  | cons j rest ih =>
    rw [List.map_cons,List.sum_cons,ih]
    change _ = ∑ i : Fin (rest.length + 1), f ((j :: rest).get i)
    rw [Fin.sum_univ_succ]
    rfl
private theorem optSum {X : Type} (f : X → ℝ) (r : Option (List X)) :
    ((r.getD []).map f).sum = r.elim 0 (fun cs => ∑ i : Fin cs.length, f (cs.get i)) := by
  cases r with
  | none => rfl
  | some cs => exact sumIndex f cs
private theorem intBit (b : Bool) :
    ((show Int from if b then 1 else 0) : ℝ) = if b then 1 else 0 := by
  cases b <;> norm_num
end FlightCosts

theorem sameAirCost (p : GParam) (d : GInput p) (x : GPlan p) :
    (gold p).value d x = (submitted p).value d x := by
  dsimp only [gold,WholeReference.model,submitted]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro l _
    exact congrArg (d.advanceCost l * ·) (FlightCosts.intBit (x.advanceCancel l))
  · apply Finset.sum_congr rfl
    intro s _
    apply congrArg (d.probability s * ·)
    apply congrArg₂ (· + ·) _ rfl
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro l _
      exact congrArg (d.liveCost s l * ·) (FlightCosts.intBit (x.liveCancel s l))
    · apply Finset.sum_congr rfl
      intro a _
      exact FlightCosts.optSum (fun c => d.swapCost a (d.copyOf s c) + d.delayCost s c) (x.route s a)
theorem emptyAir (p : GParam) (d : GInput p) (x : GPlan p)
    (hx : ∀ s a, x.route s a = some []) :
    (gold p).feasible d x ↔
    (submitted p).feasible d x ∧ (∀ s a, d.ready s a ≤ d.horizon s) := by
  cases x with
  | mk adv live routes q =>
    have fr : routes = fun _ _ => some [] := funext (fun s => funext (hx s))
    subst routes
    let cancels := ∀ s f, (if adv f then (1 : Int) else 0) + (if live s f then 1 else 0) = 1
    let caps := ∀ s o, 0 ≤ d.capacity s o
    let bases := ∀ s b, (d.required b : Int) ≤ (∑ a, if d.startAirport s a = d.baseAirport b then (1 : Int) else 0) + (q s b : Int)
    let X : GPlan p := ⟨adv,live,fun _ _ => some [],q⟩
    have base : (gold p).feasible d X ↔
        (cancels ∧ caps ∧ bases) ∧ (∀ s a, d.ready s a ≤ d.horizon s) := by
      constructor
      · rintro ⟨r,f,o,b⟩
        refine ⟨⟨?_,?_,b⟩,fun s a => (r s a [] rfl).2⟩
        · intro s l
          have h := f s l
          change (∑ a : A p, ([].count l : Int)) + (if adv l then (1:Int) else 0) +
            (if live s l then 1 else 0) = 1 at h
          simpa using h
        · intro s k
          have h := o s k
          change (∑ a : A p, (0:Int)) ≤ d.capacity s k at h
          simpa using h
      · rintro ⟨⟨f,o,b⟩,r⟩
        refine ⟨?_,?_,?_,b⟩
        · intro s a cs h
          change some [] = some cs at h
          cases h
          exact ⟨List.nodup_nil,r s a⟩
        · intro s l
          change (∑ a : A p, ([].count l : Int)) + (if adv l then (1:Int) else 0) +
            (if live s l then 1 else 0) = 1
          simpa using f s l
        · intro s k
          change (∑ a : A p, (0:Int)) ≤ d.capacity s k
          simpa using o s k
    rw [base]
    refine and_congr ?_ Iff.rfl
    simp only [submitted,X,Option.elim]
    have noneIn {α : Type} (P : Fin ([] : List α).length → Prop) : (∀ j, P j) ↔ True :=
      iff_of_true (fun i => Fin.elim0 i) trivial
    simp [noneIn,cancels,caps,bases]
    refine and_congr ?_ (and_congr Iff.rfl ?_)
    · apply forall_congr'
      intro s
      apply forall_congr'
      intro l
      split_ifs <;> norm_num
    · apply forall_congr'
      intro s
      apply forall_congr'
      intro b
      norm_cast
end
#print axioms effective
#print axioms sameAirCost
#print axioms emptyAir
