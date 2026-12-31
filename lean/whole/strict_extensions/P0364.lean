import Parameterized
import Mathlib.Tactic.NormNum

namespace Traffic364
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

def net : GParam := ⟨4,12,2,2,1⟩
def edge (u v : Node net) : Edge net :=
  ⟨((u.val+3-v.val)%4 * 4 + v.val)%12, Nat.mod_lt _ (by decide)⟩
def data : GInput net where
  src e := ⟨(e.val + e.val/4 + 1)%4, Nat.mod_lt _ (by decide)⟩
  dst e := ⟨e.val%4, Nat.mod_lt _ (by decide)⟩
  length _ := 1
  lanes _ := 1
  travel _ := 1
  capacity _ := 3
  green e := ⟨(e.val + e.val/4)%4,Nat.mod_lt _ (by decide)⟩
  group v := ⟨v.val%2,Nat.mod_lt _ (by decide)⟩
  position v := (v.val,0)
  neighbors := 1
  controlInterval := 1
  minGreen := 1
  maxGreen := 1
  periodic := 2
  yellow := 1
  red := 1
  baseRate := 1
  multiplier _ := 1
  route u v := if u = v then [] else [edge u v]
  journeys _ _ := []
  draws _ _ _ := 0

def evaluation (t : Fin (net.seconds+1)) : Bool := decide (t.val > 0)
def origins (_ : Node net) := true
def index (v : Node net) := v.val
def nearby (a : Agent net) : List (Agent net) := [⟨(a.val+1)%2,Nat.mod_lt _ (by decide)⟩]
def rotation (_ : Node net) (c : Fin 4) : Fin 4 := ⟨(c.val+1)%4,Nat.mod_lt _ (by decide)⟩
def initial (v : Node net) : Fin 4 := ⟨v.val%4,Nat.mod_lt _ (by decide)⟩
def previous (_ : Agent net) := false
def offControl (_ : Episode net) (_ : Fin net.seconds) := rotation
def hold : Policy net := fun _ _ _ _ => false

private theorem lengthCount (es : RoadList net) (base : ℝ) :
    (es.map data.length).foldl (·+·) base = base + es.length := by
  induction es generalizing base with
  | nil => simp
  | cons a es ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    simp only [data,List.length_cons,Nat.cast_add,Nat.cast_one,Nat.cast_succ]
    rw [add_assoc,add_comm (1:ℝ)]

private theorem ends : ∀ u v : Node net, u ≠ v →
    data.src (edge u v) = u ∧ data.dst (edge u v) = v := by decide

theorem admitted : (WholeReference.model net).accepts data := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,?_,by norm_num [data],?_,?_,?_,?_,?_⟩
  · intro a
    norm_num [data]
  · intro v
    norm_num [data]
  · intro u v huv
    have path : data.route u v = [edge u v] := if_neg huv
    rw [path]
    have link : links data u v [edge u v] := by simpa only [links] using ends u v huv
    refine ⟨link,u,v,huv,link,?_⟩
    intro s hs
    unfold lengthOf
    rw [lengthCount,lengthCount]
    cases s with
    | nil => exact (huv (by simpa only [links] using hs)).elim
    | cons e s =>
      simp only [List.length_cons,zero_add]
      exact Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le _))
  · simp [data]
  · intro ep t
    apply Finset.prod_pos
    intro o _
    simpa [data] using Real.exp_pos (-(poissonMean data o t.val))
  · intro e t a
    norm_num [data]

theorem manuscriptAdmitted :
    externalInputs net data evaluation origins index nearby rotation initial previous offControl := by
  refine ⟨by decide,?_,by decide,by decide,?_⟩
  · intro a
    norm_num [data]
  · intro u v huv
    have path : data.route u v = [edge u v] := if_neg huv.2
    rw [path]
    refine ⟨⟨by simp,?_,?_⟩,?_⟩
    · intro j
      have h0 : j = ⟨0,by simp⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
      cases h0
      exact ⟨fun _ => (ends u v huv.2).1,fun _ => (ends u v huv.2).2⟩
    · intro j k h
      have hj := j.isLt
      have hk := k.isLt
      simp only [List.length_cons,List.length_nil] at hj hk
      omega
    · intro path valid
      have h := Nat.succ_le_of_lt valid.1
      simp only [data,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr h
end
end Traffic364
#print axioms Traffic364.admitted
#print axioms Traffic364.manuscriptAdmitted


namespace Traffic364
open WholeReference
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

private def quiet {p : GParam} (s : State p) :=
  (∀ e, s.queue e = []) ∧ (∀ e, s.outside e = []) ∧ s.traffic = [] ∧
  s.created = s.finished ∧ s.sampled = 0

variable {p : GParam} {s : State p}

private theorem foldSame {α β : Type} (step : α → β → α) (acc : α)
    (xs : List β) (fix : ∀ x, step acc x = acc) : xs.foldl step acc = acc := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,fix,ih]

private theorem admitSame (d : Input p) (h : quiet s) (t : Nat) (e : Edge p) :
    admit d t s e = s := by
  have update : Function.update s.outside e [] = s.outside := by
    rw [← h.2.1 e]
    exact Function.update_eq_self e s.outside
  simp [admit,h.2.1 e,update]

private theorem dischargeSame (d : Input p) (h : quiet s) (t : Nat) (v : Node p) :
    discharge d t s v = s := by
  dsimp only [discharge]
  split
  · rfl
  · apply foldSame
    intro e
    split
    · apply foldSame
      intro _
      simp [release,h.1 e]
    · rfl

private theorem quietTick (d : Input p) (x : Policy p) (e : Episode p)
    (t : Fin p.seconds) (empty : d.journeys e t = []) (h : quiet s) :
    quiet (tick d x e s t) := by
  let s₁ := if t.val % d.controlInterval = 0 then choose d s x e t else s
  have h₁ : quiet s₁ := by dsimp only [s₁]; split <;> exact h
  have adm : (List.finRange p.roads).foldl (admit d t.val) s₁ = s₁ :=
    foldSame _ _ _ (admitSame d h₁ t.val)
  have done : finishTravel t.val s₁ = s₁ := by
    simp [finishTravel,h₁.2.2.1]
    rw [← h₁.2.2.1]
  let s₂ := {s₁ with lights := updateLight d s₁ t.val}
  have h₂ : quiet s₂ := h₁
  have dischargeAll : (List.finRange p.nodes).foldl (fun a j =>
        discharge d t.val a ⟨(t.val+j.val)%p.nodes,Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩) s₂ = s₂ :=
    foldSame _ _ _ (fun _ => dischargeSame d h₂ t.val _)
  unfold tick
  simp only [empty,List.foldl_nil,adm,done,dischargeAll]
  split
  · refine ⟨h₂.1,h₂.2.1,h₂.2.2.1,h₂.2.2.2.1,?_⟩
    change s₂.sampled + ∑ e, (s₂.queue e).length = 0
    simp [h₁.1,h₁.2.2.2.2]
  · exact h₂

private theorem quietRun (d : Input p) (x : Policy p) (e : Episode p)
    (empty : ∀ t, d.journeys e t = []) (ts : List (Fin p.seconds)) (h : quiet s) :
    quiet (ts.foldl (tick d x e) s) := by
  induction ts generalizing s with
  | nil => exact h
  | cons t _ ih => exact ih (quietTick d x e t (empty t) h)

private theorem startQuiet (p : GParam) : quiet (init p) :=
  ⟨fun _ => rfl,fun _ => rfl,rfl,rfl,rfl⟩

private theorem quietInvariant (d : Input p) (h : quiet s) : invariant d s := by
  simp [invariant,occupied,h.1,h.2.1,h.2.2.1,h.2.2.2.1]

theorem feasible : (WholeReference.model net).feasible data hold := by
  intro e n _
  exact quietInvariant _ (quietRun data hold e (fun _ => rfl) _ (startQuiet _))

theorem zeroValue : (WholeReference.model net).value data hold = 0 := by
  have samples : ∀ e, (run data hold e).sampled = 0 := fun e =>
    (quietRun data hold e (fun _ => rfl) _ (startQuiet _)).2.2.2.2
  simp [WholeReference.model,samples]

end
end Traffic364
#print axioms Traffic364.feasible
#print axioms Traffic364.zeroValue


namespace Traffic364
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000
set_option pp.proofs false

private abbrev ep : Episode net := ⟨0,by decide⟩
private abbrev v : Node net := ⟨0,by decide⟩
private abbrev t0 : Fin net.seconds := ⟨0,by decide⟩
private abbrev t1 : Fin net.seconds := ⟨1,by decide⟩
private abbrev s1 : Fin (net.seconds+1) := ⟨1,by decide⟩
private abbrev first : Edge net := ⟨0,by decide⟩

theorem excluded (value : GValue net) :
    ¬ submittedPairs net data evaluation origins index nearby rotation initial previous offControl hold value := by
  rintro ⟨x,rows,obs,_⟩
  change x.1.1.1.1.1 = hold at obs
  rcases rows with ⟨_,_,_,_,_,action,_,_,_,_,_,_,occupancy,_,load,_,_,_,_,_,_,_,_,initialization,selection,forced,advance,_,_⟩
  let phase := x.1.2.1.1.2
  let elapsed := x.1.2.1.2.1
  let clear := x.1.2.1.2.2.1
  let chosen := x.1.2.1.2.2.2
  let selected := chosen ep 1 v
  let target := x.1.2.2.1.1
  let used := x.2.2.1.2.1
  have initialRow := initialization ep v
  have unchanged : x.1.2.2.1.2 ep 0 v ≠ true := by
    intro sw
    have h := ((forced ep t0 v).2.1 sw).2.1
    change 1 ≤ x.1.2.1.2.1 ep 0 v at h
    rw [initialRow.2.1] at h
    exact (by decide : ¬ 1 ≤ (0:Nat)) h
  have nextStep := advance ep t0 v
  have ph : phase ep 1 v = 0 := by
    exact nextStep.1.trans ((if_neg unchanged).trans initialRow.1)
  have ready : clear ep 1 v = 0 := by
    exact nextStep.2.1.trans ((if_neg unchanged).trans initialRow.2.2)
  have age : elapsed ep 1 v = 1 := by
    have h : x.1.2.1.2.2.1 ep 0 v ≤ 0 := le_of_eq initialRow.2.2
    exact nextStep.2.2.trans ((if_neg unchanged).trans
      ((if_pos h).trans (congrArg Nat.succ initialRow.2.1)))
  have mand := forced ep t1 v
  have must := mand.2.2.1 ⟨by exact le_trans (le_of_eq ready) (Nat.zero_le _), le_of_eq age.symm⟩
  have ne : target ep 1 v ≠ phase ep 1 v := (mand.2.1 must.1).2.2
  have ctrl : ∃ k : Fin (net.seconds+1), t1.val = k.val*data.controlInterval := ⟨s1,rfl⟩
  have act := (action ep t1 (data.group v)).1 ctrl
  rw [obs] at act
  have idle : x.1.1.2.1.2 ep t1.val (data.group v) ≠ true :=
    fun ht => Bool.false_ne_true (act.symm.trans ht)
  have pick := selection ep t1 v ctrl
  rw [if_neg idle] at pick
  have empty : ∀ a, used ep 1 a = 0 := by
    intro a
    have occ0 := (occupancy ep s1 a).2.1
    have load0 := (load ep t1 a).1
    have journeys0 : ∀ t, data.journeys ep t = [] := fun _ => rfl
    simp only [journeys0,List.length_nil,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at occ0 load0
    exact load0.trans occ0
  have tie := (pick.2.2 first rfl).2
  have smallest : selected ≤ first := by
    apply tie
    change ((used ep 1 first : ℝ) / _) = ((used ep 1 selected : ℝ) / _)
    rw [empty,empty]
    simp
  have eqedge : selected = first := Fin.ext (Nat.eq_zero_of_le_zero smallest)
  apply ne
  calc
    target ep 1 v = data.green selected := pick.2.1
    _ = data.green first := congrArg data.green eqedge
    _ = 0 := rfl
    _ = phase ep 1 v := ph.symm

end
end Traffic364
#print axioms Traffic364.excluded

namespace Traffic364
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 3000

/-- This is a discrepancy of observable policy/value pairs, not a claim
    of unequal optimal objective values. Both inputs have passed admission. -/
theorem difference :
    (WholeReference.model net).accepts data ∧
    externalInputs net data evaluation origins index nearby rotation initial previous offControl ∧
    ¬ samePairs net data evaluation origins index nearby rotation initial previous offControl := by
  refine ⟨admitted,manuscriptAdmitted,?_⟩
  intro eq
  exact excluded 0 (((eq admitted).2 hold 0).mpr ⟨hold,feasible,rfl,zeroValue⟩)

end
end Traffic364
#print axioms Traffic364.difference

/- Suggested local repair, separate from the imported candidate. The
   original target remains the input to density maximization. Only the
   different-target test and the new phase use the effective target. -/
namespace SignalRepair
set_option autoImplicit false

def effective (rotate : Fin 4 → Fin 4) (age limit : Nat) (current requested : Fin 4) :=
  if limit ≤ age ∧ requested = current then rotate current else requested

theorem unchanged (rotate : Fin 4 → Fin 4) (age limit : Nat) (current requested : Fin 4)
    (ok : age < limit ∨ requested ≠ current) :
    effective rotate age limit current requested = requested := by
  apply if_neg
  rintro ⟨late,same⟩
  exact ok.elim (fun lt => (Nat.not_lt.mpr late) lt) (fun ne => ne same)

theorem forced (rotate : Fin 4 → Fin 4) (cycle : ∀ c, rotate c ≠ c)
    (age minimum limit : Nat) (ordered : minimum ≤ limit) (late : limit ≤ age)
    (current requested : Fin 4) :
    minimum ≤ age ∧ effective rotate age limit current requested ≠ current ∧
    (requested = current → effective rotate age limit current requested = rotate current) := by
  refine ⟨le_trans ordered late, ?_, fun h => if_pos ⟨late,h⟩⟩
  by_cases h : requested = current
  · rw [effective, if_pos ⟨late,h⟩]
    exact cycle current
  · rw [unchanged rotate age limit current requested (.inr h)]
    exact h

theorem cycleFour (v : WholeReference.Node Traffic364.net) :
    ∀ c, Traffic364.rotation v c ≠ c := by
  intro c eq
  have bad : (c.val + 1) % 4 = c.val := congrArg Fin.val eq
  omega
end SignalRepair
#print axioms SignalRepair.unchanged
#print axioms SignalRepair.forced
#print axioms SignalRepair.cycleFour

theorem checkedFamilySeparation :
    ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧
      ∃ a b c e f g h i, externalInputs p d a b c e f g h i ∧
        ¬ samePairs p d a b c e f g h i :=
  ⟨Traffic364.net, Traffic364.data, Traffic364.admitted, _, _, _, _, _, _, _, _,
    Traffic364.difference.2⟩
#print axioms checkedFamilySeparation

theorem extensionWitness :
  ∃ p : GParam, ∃ d : GInput p, (WholeReference.model p).accepts d ∧ ∃ aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7, externalInputs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 ∧ ¬ samePairs p d aux0 aux1 aux2 aux3 aux4 aux5 aux6 aux7 :=
  checkedFamilySeparation
#print axioms extensionWitness
