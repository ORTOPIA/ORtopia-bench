import Submission
import PlanGraph
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.PushNeg
open WholeReference PlanGraph Classical
open scoped BigOperators
namespace PickFinish
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {p : Parameter}




def flag (b : Bool) : ℕ := if b then 1 else 0
theorem nn (b : Bool) : 0 ≤ bit b := by cases b <;> simp [bit]
theorem castFlag (b : Bool) : (flag b : ℝ) = bit b := by cases b <;> simp [flag,bit]
theorem mark (b : Bool) : (if b then 1 else 0 : ℝ) = bit b := rfl
theorem value (b : Bool) : (if b then 1 else 0 : ℕ) = flag b := rfl
theorem natEq (a b : Nat) : a = b ↔ (a:ℝ) = (b:ℝ) := by simp
theorem natLe (a b : Nat) : a ≤ b ↔ (a:ℝ) ≤ (b:ℝ) := by simp
theorem combine {α : Type} [Fintype α] (f : α → Bool) (b : ℝ) (pos : 0 ≤ b)
    (h : (∑ a, bit (f a)) ≤ 1) (w : ∀ i, bit (f i) ≤ b) : (∑ a, bit (f a)) ≤ b := by
  by_cases e : ∃ i, f i = true
  · obtain ⟨i,hi⟩ := e
    have eq := w i
    simp only [hi,bit,if_true] at eq
    exact h.trans eq
  · push_neg at e
    simp [e,bit,pos]
variable {n : ℕ}
def count (v : Fin n → Bool) := ∑ i, flag (v i)
def trim (r : Path n) (v : Fin n → Bool) : Path n :=
  {r with order := fun i => if i = last n then count v + 1 else r.order i}
theorem firstLast (n : ℕ) : first n ≠ last n := by simp [first,last,Fin.ext_iff]
theorem actualFirst (a : Fin n) : actual a ≠ first n := by
  rw [Ne,Fin.ext_iff]; simp [actual,first]; omega
theorem actualLast (a : Fin n) : actual a ≠ last n := by
  rw [Ne,Fin.ext_iff]; simp [actual,last]; omega
def candidatePath (r : Path n) (v : Fin n → Bool) (M : ℝ) : Prop :=
  (∀ i j, if i ≠ j ∧ i ≠ last n ∧ j ≠ first n
    then (r.order j:ℝ) ≥ (r.order i:ℝ)+1-M*(1-bit (r.arc i j)) else r.arc i j = false) ∧
  (∑ j, flag (r.arc (first n) j)) = 1 ∧ (∑ i, flag (r.arc i (last n))) = 1 ∧
  r.order (first n) = 0 ∧ r.order (last n) ≤ count v + 1 ∧
  (∀ i, (∑ j, flag (r.arc j (actual i))) = flag (v i) ∧
        (∑ j, flag (r.arc (actual i) j)) = flag (v i) ∧ r.order (actual i) ≤ count v)
theorem projectPath (r : Path n) (v : Fin n → Bool) (M : ℝ) (h : candidatePath r v M) :
    pathOk r v M := by
  rcases h with ⟨edge,ini,fin,z,_,all⟩
  refine ⟨z,?_,?_,?_,?_,?_⟩
  · simpa only [natEq,Nat.cast_sum,castFlag,Nat.cast_one] using ini
  · simpa only [natEq,Nat.cast_sum,castFlag,Nat.cast_one] using fin
  · intro i
    exact ⟨by simpa using edge i i,by simpa using edge i (first n),by simpa using edge (last n) i⟩
  · intro i
    have a := all i
    simp only [natEq,natLe,count,Nat.cast_sum,castFlag] at a
    exact ⟨a.2.1,a.1,a.2.2⟩
  · intro i j ne l f
    simpa only [if_pos (show i ≠ j ∧ i ≠ last n ∧ j ≠ first n from ⟨ne,l,f⟩)] using edge i j

theorem pathBound (r : Path n) (v : Fin n → Bool) (M : ℝ) (h : pathOk r v M) (i : Node n)
    (ne : i ≠ last n) : r.order i ≤ count v := by
  refine Fin.lastCases ?_ (fun j => ?_) i ne
  · exact fun e => False.elim (e rfl)
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · intro _
      change r.order (first n) ≤ _
      rw [h.1]; exact Nat.zero_le _
    · intro _
      change r.order (actual k) ≤ _
      simpa only [natLe,count,Nat.cast_sum,castFlag] using (h.2.2.2.2.1 k).2.2

theorem embedPath (r : Path n) (v : Fin n → Bool) (M : ℝ) (pos : 0 ≤ M) (h : pathOk r v M) :
    candidatePath (trim r v) v M := by
  rcases h with ⟨z,ini,fin,nof,all,edge⟩
  refine ⟨?_,?_,?_,by simp [trim,firstLast,z],by simp [trim],?_⟩
  · intro i j
    split
    · rename_i e
      simp only [trim,if_neg e.2.1]
      split
      · have b : (r.order i:ℝ) ≤ count v := by
          exact_mod_cast pathBound r v M ⟨z,ini,fin,nof,all,edge⟩ i e.2.1
        have u : 0 ≤ M*(1-bit (r.arc i j)) :=
          mul_nonneg pos (by cases a : r.arc i j <;> norm_num [bit])
        push_cast; linarith
      · exact edge i j e.1 e.2.1 e.2.2
    · rename_i e
      by_cases a : i=j
      · subst i; exact (nof j).1
      by_cases b : i=last n
      · subst i; exact (nof j).2.2
      have c : j = first n := by by_contra c; exact e ⟨a,b,c⟩
      subst j; exact (nof i).2.1
  · simpa only [trim,natEq,Nat.cast_sum,castFlag,Nat.cast_one] using ini
  · simpa only [trim,natEq,Nat.cast_sum,castFlag,Nat.cast_one] using fin
  · intro i
    simp only [trim,if_neg (actualLast i),natEq,natLe,count,Nat.cast_sum,castFlag]
    exact ⟨(all i).2.1,(all i).1,(all i).2.2⟩
def numbered (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun d => ((GPlan p) × (ℝ))
  accepts := fun _ => True
  feasible := fun d x => ((∀ v3 : (Fin (WholeReference.Parameter.orders p)), ((∑ v8 : (Fin (WholeReference.Parameter.robots p)), (if (((WholeReference.Plan.assignment (Prod.fst x)) v3) = v8) then ((1) : (Nat)) else (0))) = (1))) ∧ (∀ v25 : (Fin (WholeReference.Parameter.robots p)), ((∑ v30 : (Fin (WholeReference.Parameter.orders p)), (if (((WholeReference.Plan.assignment (Prod.fst x)) v30) = v25) then ((1) : (Nat)) else (0))) ≤ (WholeReference.Input.maxOrders d))) ∧ (∀ v48 : (Fin (WholeReference.Parameter.shelves p)), ((∑ v53 : (Fin (WholeReference.Parameter.pickers p)), (if (((WholeReference.Plan.pickerVisits (Prod.fst x)) v53 v48) = (true)) then ((1) : (Nat)) else (0))) ≤ (1))) ∧ (∀ v71 : (Fin (WholeReference.Parameter.pickers p)), (∀ v75 : (Fin (WholeReference.Parameter.shelves p)), ((if (((WholeReference.Plan.pickerVisits (Prod.fst x)) v71 v75) = (true)) then ((1) : (Nat)) else (0)) ≤ (∑ v93 : (Fin (WholeReference.Parameter.robots p)), (if (((WholeReference.Plan.robotVisits (Prod.fst x)) v93 v75) = (true)) then ((1) : (Nat)) else (0)))))) ∧ (∀ v110 : (Fin (WholeReference.Parameter.robots p)), (∀ v114 : (Fin (WholeReference.Parameter.shelves p)), ((if (((WholeReference.Plan.robotVisits (Prod.fst x)) v110 v114) = (true)) then ((1) : (Nat)) else (0)) ≤ (∑ v132 : (Fin (WholeReference.Parameter.pickers p)), (if (((WholeReference.Plan.pickerVisits (Prod.fst x)) v132 v114) = (true)) then ((1) : (Nat)) else (0)))))) ∧ (∀ v149 : (Fin (WholeReference.Parameter.robots p)), (∀ v153 : (Fin (WholeReference.Parameter.shelves p)), (∀ v157 : (Fin (WholeReference.Parameter.products p)), ((((WholeReference.Plan.quantity (Prod.fst x)) v149 v153 v157) ≥ (0)) ∧ ((if (((WholeReference.Plan.item (Prod.fst x)) v149 v153 v157) = (true)) then ((1) : (ℝ)) else (0)) ≤ ((WholeReference.Plan.quantity (Prod.fst x)) v149 v153 v157)) ∧ (((WholeReference.Plan.quantity (Prod.fst x)) v149 v153 v157) ≤ (((WholeReference.Input.stock d) v153 v157) * (if (((WholeReference.Plan.item (Prod.fst x)) v149 v153 v157) = (true)) then ((1) : (ℝ)) else (0)))) ∧ (((WholeReference.Plan.quantity (Prod.fst x)) v149 v153 v157) ≤ (((WholeReference.Input.stock d) v153 v157) * (if (((WholeReference.Plan.robotVisits (Prod.fst x)) v149 v153) = (true)) then ((1) : (ℝ)) else (0)))))))) ∧ (∀ v248 : (Fin (WholeReference.Parameter.robots p)), (∀ v252 : (Fin (WholeReference.Parameter.shelves p)), ((∑ v257 : (Fin (WholeReference.Parameter.products p)), (if (((WholeReference.Plan.item (Prod.fst x)) v248 v252 v257) = (true)) then ((1) : (Nat)) else (0))) ≥ (if (((WholeReference.Plan.robotVisits (Prod.fst x)) v248 v252) = (true)) then ((1) : (Nat)) else (0))))) ∧ (∀ v288 : (Fin (WholeReference.Parameter.robots p)), (∀ v292 : (Fin (WholeReference.Parameter.products p)), ((∑ v297 : (Fin (WholeReference.Parameter.shelves p)), ((WholeReference.Plan.quantity (Prod.fst x)) v288 v297 v292)) = (∑ v308 : (Fin (WholeReference.Parameter.orders p)), (((WholeReference.Input.demand d) v308 v292) * (if (((WholeReference.Plan.assignment (Prod.fst x)) v308) = v288) then ((1) : (ℝ)) else (0))))))) ∧ (∀ v330 : (Fin (WholeReference.Parameter.shelves p)), (∀ v334 : (Fin (WholeReference.Parameter.products p)), ((∑ v339 : (Fin (WholeReference.Parameter.robots p)), ((WholeReference.Plan.quantity (Prod.fst x)) v339 v330 v334)) ≤ ((WholeReference.Input.stock d) v330 v334)))) ∧ (∀ v355 : (Fin (WholeReference.Parameter.robots p)), (((∑ v361 : (Fin (WholeReference.Parameter.shelves p)), (∑ v365 : (Fin (WholeReference.Parameter.products p)), (((WholeReference.Input.weight d) v365) * ((WholeReference.Plan.quantity (Prod.fst x)) v355 v361 v365)))) ≤ (WholeReference.Input.weightMax d)) ∧ ((∑ v384 : (Fin (WholeReference.Parameter.shelves p)), (∑ v388 : (Fin (WholeReference.Parameter.products p)), (((WholeReference.Input.volume d) v388) * ((WholeReference.Plan.quantity (Prod.fst x)) v355 v384 v388)))) ≤ (WholeReference.Input.volumeMax d)))) ∧ (let v406 : ((v407 : (Nat)) → (((Fin (v407 + (2))) → ((Fin (v407 + (2))) → (Bool))) → (((Fin (v407 + (2))) → (Nat)) → (((Fin v407) → (Bool)) → ((ℝ) → (Prop)))))) := (fun v436 : (Nat) => (fun v438 : ((Fin (v436 + (2))) → ((Fin (v436 + (2))) → (Bool))) => (fun v450 : ((Fin (v436 + (2))) → (Nat)) => (fun v457 : ((Fin v436) → (Bool)) => (fun v462 : (ℝ) => (let v464 : (Fin (v436 + (2))) := (Fin.castSucc (Fin.last v436)); (let v472 : (Fin (v436 + (2))) := (Fin.last (v436 + (1))); (let v481 : (Nat) := (∑ v483 : (Fin v436), (if ((v457 v483) = (true)) then ((1) : (Nat)) else (0))); ((∀ v497 : (Fin (v436 + (2))), (∀ v502 : (Fin (v436 + (2))), (if ((v497 ≠ v502) ∧ (v497 ≠ v472) ∧ (v502 ≠ v464)) then ((↑((v450 v502)) : (ℝ)) ≥ (((↑((v450 v497)) : (ℝ)) + (1)) - (v462 * (((1) : (ℝ)) - (if ((v438 v497 v502) = (true)) then ((1) : (ℝ)) else (0)))))) else ((v438 v497 v502) = (false))))) ∧ ((∑ v556 : (Fin (v436 + (2))), (if ((v438 v464 v556) = (true)) then ((1) : (Nat)) else (0))) = (1)) ∧ ((∑ v574 : (Fin (v436 + (2))), (if ((v438 v574 v472) = (true)) then ((1) : (Nat)) else (0))) = (1)) ∧ ((v450 v464) = (0)) ∧ ((v450 v472) ≤ (v481 + (1))) ∧ (∀ v603 : (Fin v436), (((∑ v608 : (Fin (v436 + (2))), (if ((v438 v608 (Fin.castSucc (Fin.castSucc v603))) = (true)) then ((1) : (Nat)) else (0))) = (if ((v457 v603) = (true)) then ((1) : (Nat)) else (0))) ∧ ((∑ v637 : (Fin (v436 + (2))), (if ((v438 (Fin.castSucc (Fin.castSucc v603)) v637) = (true)) then ((1) : (Nat)) else (0))) = (if ((v457 v603) = (true)) then ((1) : (Nat)) else (0))) ∧ ((v450 (Fin.castSucc (Fin.castSucc v603))) ≤ v481)))))))))))); ((∀ v673 : (Fin (WholeReference.Parameter.robots p)), (v406 (WholeReference.Parameter.shelves p) (WholeReference.Path.arc ((WholeReference.Plan.robotPath (Prod.fst x)) v673)) (WholeReference.Path.order ((WholeReference.Plan.robotPath (Prod.fst x)) v673)) ((WholeReference.Plan.robotVisits (Prod.fst x)) v673) (WholeReference.Input.pathM d))) ∧ (∀ v700 : (Fin (WholeReference.Parameter.pickers p)), (v406 (WholeReference.Parameter.shelves p) (WholeReference.Path.arc ((WholeReference.Plan.pickerPath (Prod.fst x)) v700)) (WholeReference.Path.order ((WholeReference.Plan.pickerPath (Prod.fst x)) v700)) ((WholeReference.Plan.pickerVisits (Prod.fst x)) v700) (WholeReference.Input.pathM d))) ∧ (∀ v727 : (Fin (WholeReference.Parameter.shelves p)), (v406 (WholeReference.Parameter.robots p) (WholeReference.Path.arc ((WholeReference.Plan.queue (Prod.fst x)) v727)) (WholeReference.Path.order ((WholeReference.Plan.queue (Prod.fst x)) v727)) (fun v747 : (Fin (WholeReference.Parameter.robots p)) => ((WholeReference.Plan.robotVisits (Prod.fst x)) v747 v727)) (WholeReference.Input.serviceOrderM d))))) ∧ (∀ v759 : (Fin (WholeReference.Parameter.robots p)), (∀ v763 : (Fin ((WholeReference.Parameter.shelves p) + (2))), ((v763 ≠ (Fin.castSucc (Fin.last (WholeReference.Parameter.shelves p)))) → ((((WholeReference.Plan.robotArrival (Prod.fst x)) v759 v763) ≥ (0)) ∧ (((WholeReference.Plan.robotArrival (Prod.fst x)) v759 v763) ≥ (((WholeReference.Input.firstRobotWalk d) v759 v763) * (if (((WholeReference.Path.arc ((WholeReference.Plan.robotPath (Prod.fst x)) v759)) (Fin.castSucc (Fin.last (WholeReference.Parameter.shelves p))) v763) = (true)) then ((1) : (ℝ)) else (0)))))))) ∧ (∀ v817 : (Fin (WholeReference.Parameter.pickers p)), (∀ v821 : (Fin ((WholeReference.Parameter.shelves p) + (2))), ((v821 ≠ (Fin.castSucc (Fin.last (WholeReference.Parameter.shelves p)))) → ((((WholeReference.Plan.pickerArrival (Prod.fst x)) v817 v821) ≥ (0)) ∧ (((WholeReference.Plan.pickerArrival (Prod.fst x)) v817 v821) ≥ (((WholeReference.Input.firstPickerWalk d) v817 v821) * (if (((WholeReference.Path.arc ((WholeReference.Plan.pickerPath (Prod.fst x)) v817)) (Fin.castSucc (Fin.last (WholeReference.Parameter.shelves p))) v821) = (true)) then ((1) : (ℝ)) else (0)))))))) ∧ (∀ v875 : (Fin (WholeReference.Parameter.robots p)), (∀ v879 : (Fin (WholeReference.Parameter.shelves p)), ((((WholeReference.Plan.pickStart (Prod.fst x)) v875 v879) ≥ (0)) ∧ (((WholeReference.Plan.robotArrival (Prod.fst x)) v875 (Fin.castSucc (Fin.castSucc v879))) ≤ (((WholeReference.Input.startM d) v879) * (if (((WholeReference.Plan.robotVisits (Prod.fst x)) v875 v879) = (true)) then ((1) : (ℝ)) else (0)))) ∧ (((WholeReference.Plan.pickStart (Prod.fst x)) v875 v879) ≤ (((WholeReference.Input.startM d) v879) * (if (((WholeReference.Plan.robotVisits (Prod.fst x)) v875 v879) = (true)) then ((1) : (ℝ)) else (0))))))) ∧ (∀ v944 : (Fin (WholeReference.Parameter.pickers p)), (∀ v948 : (Fin (WholeReference.Parameter.shelves p)), (((WholeReference.Plan.pickerArrival (Prod.fst x)) v944 (Fin.castSucc (Fin.castSucc v948))) ≤ (((WholeReference.Input.startM d) v948) * (if (((WholeReference.Plan.pickerVisits (Prod.fst x)) v944 v948) = (true)) then ((1) : (ℝ)) else (0)))))) ∧ (∀ v979 : (Fin (WholeReference.Parameter.robots p)), (∀ v983 : (Fin (WholeReference.Parameter.shelves p)), (let v987 : (ℝ) := (∑ v989 : (Fin (WholeReference.Parameter.products p)), ((WholeReference.Input.handling d) * (if (((WholeReference.Plan.item (Prod.fst x)) v979 v983 v989) = (true)) then ((1) : (ℝ)) else (0)))); ((∀ v1011 : (Fin ((WholeReference.Parameter.shelves p) + (2))), (((v1011 ≠ (Fin.castSucc (Fin.last (WholeReference.Parameter.shelves p)))) ∧ (v1011 ≠ (Fin.castSucc (Fin.castSucc v983)))) → ((((WholeReference.Plan.robotArrival (Prod.fst x)) v979 v1011) ≥ (((((WholeReference.Plan.pickStart (Prod.fst x)) v979 v983) + v987) + ((WholeReference.Input.robotWalk d) v983 v1011)) - (((WholeReference.Input.robotWalkM d) v983 v1011) * (((1) : (ℝ)) - (if (((WholeReference.Path.arc ((WholeReference.Plan.robotPath (Prod.fst x)) v979)) (Fin.castSucc (Fin.castSucc v983)) v1011) = (true)) then ((1) : (ℝ)) else (0)))))) ∧ (∀ v1081 : (Fin (WholeReference.Parameter.pickers p)), (((WholeReference.Plan.pickerArrival (Prod.fst x)) v1081 v1011) ≥ (((((WholeReference.Plan.pickStart (Prod.fst x)) v979 v983) + v987) + ((WholeReference.Input.pickerWalk d) v983 v1011)) - (((WholeReference.Input.pickerWalkM d) v983 v1011) * (((1) : (ℝ)) - (if (((WholeReference.Path.arc ((WholeReference.Plan.pickerPath (Prod.fst x)) v1081)) (Fin.castSucc (Fin.castSucc v983)) v1011) = (true)) then ((1) : (ℝ)) else (0)))))))))) ∧ (∀ v1135 : (Fin (WholeReference.Parameter.robots p)), ((v979 ≠ v1135) → (((WholeReference.Plan.pickStart (Prod.fst x)) v1135 v983) ≥ ((((WholeReference.Plan.pickStart (Prod.fst x)) v979 v983) + v987) - ((WholeReference.Input.serviceM d) * (((1) : (ℝ)) - (if (((WholeReference.Path.arc ((WholeReference.Plan.queue (Prod.fst x)) v983)) (Fin.castSucc (Fin.castSucc v979)) (Fin.castSucc (Fin.castSucc v1135))) = (true)) then ((1) : (ℝ)) else (0)))))))))))) ∧ (∀ v1186 : (Fin (WholeReference.Parameter.robots p)), (∀ v1190 : (Fin (WholeReference.Parameter.shelves p)), (∀ v1194 : (Fin (WholeReference.Parameter.pickers p)), (let v1198 : (ℝ) := (((WholeReference.Input.startM d) v1190) * ((((2) : (ℝ)) - (if (((WholeReference.Plan.robotVisits (Prod.fst x)) v1186 v1190) = (true)) then ((1) : (ℝ)) else (0))) - (if (((WholeReference.Plan.pickerVisits (Prod.fst x)) v1194 v1190) = (true)) then ((1) : (ℝ)) else (0)))); ((((WholeReference.Plan.pickStart (Prod.fst x)) v1186 v1190) ≥ (((WholeReference.Plan.robotArrival (Prod.fst x)) v1186 (Fin.castSucc (Fin.castSucc v1190))) - v1198)) ∧ (((WholeReference.Plan.pickStart (Prod.fst x)) v1186 v1190) ≥ (((WholeReference.Plan.pickerArrival (Prod.fst x)) v1194 (Fin.castSucc (Fin.castSucc v1190))) - v1198))))))) ∧ (∀ v1271 : (Fin (WholeReference.Parameter.pickers p)), (∀ v1275 : (Fin (WholeReference.Parameter.pickers p)), (((v1271 < v1275) ∧ (((WholeReference.Input.interchangeablePickers d) v1271 v1275) = (true))) → ((∑ v1292 : (Fin (WholeReference.Parameter.shelves p)), (((Fin.val v1292) + 1) * (if (((WholeReference.Plan.pickerVisits (Prod.fst x)) v1271 v1292) = (true)) then ((1) : (Nat)) else (0)))) ≤ (∑ v1312 : (Fin (WholeReference.Parameter.shelves p)), (((Fin.val v1312) + 1) * (if (((WholeReference.Plan.pickerVisits (Prod.fst x)) v1275 v1312) = (true)) then ((1) : (Nat)) else (0)))))))) ∧ (∀ v1332 : (Fin (WholeReference.Parameter.robots p)), (∀ v1336 : (Fin (WholeReference.Parameter.robots p)), (((v1332 < v1336) ∧ (((WholeReference.Input.interchangeableRobots d) v1332 v1336) = (true))) → ((∑ v1353 : (Fin (WholeReference.Parameter.orders p)), (((Fin.val v1353) + 1) * (if (((WholeReference.Plan.assignment (Prod.fst x)) v1353) = v1332) then ((1) : (Nat)) else (0)))) ≤ (∑ v1372 : (Fin (WholeReference.Parameter.orders p)), (((Fin.val v1372) + 1) * (if (((WholeReference.Plan.assignment (Prod.fst x)) v1372) = v1336) then ((1) : (Nat)) else (0)))))))) ∧ (((Prod.snd x) ≥ (0)) ∧ (∀ v1396 : (Fin (WholeReference.Parameter.robots p)), ((Prod.snd x) ≥ ((WholeReference.Plan.robotArrival (Prod.fst x)) v1396 (Fin.last ((WholeReference.Parameter.shelves p) + (1))))))))
  observe := fun d x => (Prod.fst x)
  value := fun d x => (Prod.snd x)
  sense := ModelJudge.Sense.min

theorem pickerLabels (x : Plan p) (a : Picker p) :
    ((∑ i : Shelf p, (i.val+1) * flag (x.pickerVisits a i) : ℕ) : ℝ) =
      ∑ i : Shelf p, (i.val+1 : ℝ) * bit (x.pickerVisits a i) := by
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_one,castFlag]
theorem orderLabels (x : Plan p) (a : Robot p) :
    (∑ i : Order p, (i.val+1) * if x.assignment i = a then 1 else 0) =
      ∑ i : Order p, if x.assignment i = a then i.val+1 else 0 := by
  simp [mul_ite]
theorem demandEq (x : Plan p) (d : Input p) (r : Robot p) (u : Product p) :
    (∑ i, d.demand i u * if x.assignment i = r then (1:ℝ) else 0) =
      ∑ i, if x.assignment i = r then d.demand i u else 0 := by simp [mul_ite]
theorem diag (d : Input p) (x : Plan p) (r : Robot p) (s : Shelf p)
    (pos : 0 ≤ d.handling) (cap : d.handling*p.products ≤ d.serviceM) :
    duration d x r s ≤ d.serviceM := by
  have e : (∑ u, bit (x.item r s u)) ≤ (∑ _ : Product p, (1:ℝ)) := by
    apply Finset.sum_le_sum
    intro u _
    cases h : x.item r s u <;> norm_num [bit]
  simp [Product] at e
  exact (mul_le_mul_of_nonneg_left e pos).trans cap
def clean (x : Plan p) : Plan p :=
  {x with
    robotPath := fun r => trim (x.robotPath r) (x.robotVisits r)
    pickerPath := fun a => trim (x.pickerPath a) (x.pickerVisits a)
    queue := fun s => trim (x.queue s) (fun r => x.robotVisits r s)
    robotArrival := fun r j => if j = first p.shelves then 0 else x.robotArrival r j
    pickerArrival := fun a j => if j = first p.shelves then 0 else x.pickerArrival a j}
theorem undo (x : Plan p) : clean (clean x) = clean x := by
  have idem {α : Type} (P : Prop) [Decidable P] (a b : α) :
      (if P then a else if P then a else b) = if P then a else b := by split <;> simp_all
  simp [clean,trim,idem]
theorem actualRA (x : Plan p) (r : Robot p) (s : Shelf p) :
    (clean x).robotArrival r (actual s) = x.robotArrival r (actual s) := by
  simp only [clean,if_neg (actualFirst s)]
theorem actualPA (x : Plan p) (r : Picker p) (s : Shelf p) :
    (clean x).pickerArrival r (actual s) = x.pickerArrival r (actual s) := by
  simp only [clean,if_neg (actualFirst s)]
theorem finish (x : Plan p) (r : Robot p) :
    (clean x).robotArrival r (last p.shelves) = x.robotArrival r (last p.shelves) := by
  simp only [clean,if_neg (Ne.symm (firstLast _))]
def legal (d : Input p) : Prop :=
  0 < p.robots ∧ 0 ≤ d.pathM ∧ 0 ≤ d.serviceOrderM ∧
  0 ≤ d.handling ∧ d.handling*p.products ≤ d.serviceM

theorem forward (d : Input p) (ok : legal d) (x : Plan p) (u : ℝ)
    (h : (numbered p).feasible d (x,u)) :
    assignmentOk d x ∧ timing d (clean x) ∧
    (∀ r, pathOk (x.robotPath r) (x.robotVisits r) d.pathM) ∧
    (∀ a, pathOk (x.pickerPath a) (x.pickerVisits a) d.pathM) ∧
    (∀ s, pathOk (x.queue s) (fun r => x.robotVisits r s) d.serviceOrderM) ∧
    ∀ r, x.robotArrival r (last p.shelves) ≤ u := by
  dsimp only [numbered] at h
  rcases h with ⟨_,qo,one,va,vr,q,item,demand,stock,weight,⟨rp,pp,sq⟩,rr,pr,rs,ps,walk,sync,il,ol,_,ub⟩
  have queue (s : Shelf p) := projectPath (x.queue s) (fun r => x.robotVisits r s) d.serviceOrderM (sq s)
  simp only [ge_iff_le,natLe,Nat.cast_sum,value,castFlag,Nat.cast_one] at one va vr item
  refine ⟨⟨qo,?_,?_,?_,stock,weight,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_⟩,
    fun r => projectPath _ _ _ (rp r),fun a => projectPath _ _ _ (pp a),queue,ub⟩
  · intro s
    exact ⟨one s,combine (fun a => x.pickerVisits a s) _ (Finset.sum_nonneg (fun _ _ => nn _))
      (one s) (fun i => va i s),fun r => vr r s⟩
  · exact fun r s => ⟨item r s,fun i => (q r s i).2⟩
  · intro r i; exact (demandEq x d r i).symm.trans (demand r i).symm
  · intro a b lt eq
    rw [← pickerLabels,← pickerLabels]
    exact_mod_cast il a b ⟨lt,eq⟩
  · intro a b lt eq
    rw [← orderLabels,← orderLabels]
    exact ol a b ⟨lt,eq⟩
  · intro r j
    by_cases e : j = first p.shelves
    · simp [clean,e]
    · simp only [clean,if_neg e]
      exact ⟨(rr r j e).1, fun _ => (rr r j e).2⟩
  · intro a j
    by_cases e : j = first p.shelves
    · simp [clean,e]
    · simp only [clean,if_neg e]
      exact ⟨(pr a j e).1, fun _ => (pr a j e).2⟩
  · intro r s
    rw [actualRA]
    exact ⟨(rs r s).1,(rs r s).2.2,(rs r s).2.1⟩
  · intro a s
    rw [actualPA]
    exact ps a s
  · intro r s j e f
    simp only [clean,trim,if_neg e,duration,Finset.mul_sum]
    exact (walk r s).1 j ⟨e,f⟩
  · intro r s a
    rw [actualRA,actualPA,sub_le_iff_le_add,max_le_iff]
    exact ⟨sub_le_iff_le_add.mp (sync r s a).1,sub_le_iff_le_add.mp (sync r s a).2⟩
  · intro r t s
    by_cases e : r=t
    · subst t
      have no := ((queue s).2.2.2.1 (actual r)).1
      have b := diag d x r s ok.2.2.2.1 ok.2.2.2.2
      change x.pickStart r s + duration d x r s - d.serviceM*(1-bit ((x.queue s).arc (actual r) (actual r))) ≤ x.pickStart r s
      rw [no]; simp [bit]; linarith
    · simp only [clean,trim,duration,Finset.mul_sum]
      exact (walk r s).2 t e

theorem backward (d : Input p) (ok : legal d) (x : Plan p) (u : ℝ) (h : (model p).feasible d (x,u)) :
    (numbered p).feasible d (clean x,u) := by
  obtain ⟨⟨qo,vis,q,demand,stock,weight,il,ol⟩,
    ⟨rr,pr,rs,ps,walk,sync,serve⟩,rp,pp,sq,ub,attain⟩ := h
  dsimp only [numbered,clean]
  refine ⟨?_,qo,?_,?_,?_,?_,?_,?_,stock,weight,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro o; simp
  · intro s
    simp only [natLe,Nat.cast_sum,Nat.cast_one,value,castFlag]
    exact (vis s).1
  · intro a s
    simp only [natLe,Nat.cast_sum,value,castFlag]
    exact (Finset.single_le_sum (f:=fun z => bit (x.pickerVisits z s))
      (fun _ _ => nn _) (Finset.mem_univ a)).trans (vis s).2.1
  · intro r s
    simp only [natLe,Nat.cast_sum,value,castFlag]
    exact (vis s).2.2 r
  · exact fun r s i => ⟨(nn _).trans ((q r s).2 i).1,(q r s).2 i⟩
  · intro r s
    simp only [ge_iff_le,natLe,Nat.cast_sum,value,castFlag]
    exact (q r s).1
  · intro r i
    exact (demand r i).symm.trans (demandEq x d r i).symm
  · exact fun r => embedPath _ _ _ ok.2.1 (rp r)
  · exact fun a => embedPath _ _ _ ok.2.1 (pp a)
  · exact fun s => embedPath _ _ _ ok.2.2.1 (sq s)
  · intro r j h
    rw [if_neg (show j ≠ first p.shelves from h)]
    exact ⟨(rr r j).1,(rr r j).2 h⟩
  · intro a j h
    rw [if_neg (show j ≠ first p.shelves from h)]
    exact ⟨(pr a j).1,(pr a j).2 h⟩
  · intro r s
    rw [if_neg (show s.castSucc.castSucc ≠ first p.shelves from actualFirst s)]
    exact ⟨(rs r s).1,(rs r s).2.2,(rs r s).2.1⟩
  · intro a s
    rw [if_neg (show s.castSucc.castSucc ≠ first p.shelves from actualFirst s)]
    exact ps a s
  · intro r s
    simp only [duration,Finset.mul_sum] at walk serve
    constructor
    · intro j h
      simp only [if_neg (show j ≠ first p.shelves from h.1)]
      exact walk r s j h.1 h.2
    · exact fun q _ => serve r q s
  · intro r s a
    have e := (max_le_iff.mp (sub_le_iff_le_add.mp (sync r s a)))
    simp only [if_neg (show s.castSucc.castSucc ≠ first p.shelves from actualFirst s)]
    exact ⟨sub_le_iff_le_add.mpr e.1,sub_le_iff_le_add.mpr e.2⟩
  · intro a b h
    have z := il a b h.1 h.2
    rw [← pickerLabels,← pickerLabels] at z
    exact Nat.cast_le.mp z
  · intro a b h
    have z := ol a b h.1 h.2
    rw [← orderLabels,← orderLabels] at z
    exact z
  · obtain ⟨r,e⟩ := attain
    exact (rr r _).1.trans (le_of_eq e)
  · intro r
    rw [if_neg (show Fin.last (p.shelves+1) ≠ first p.shelves from Ne.symm (firstLast p.shelves))]
    exact ub r

-- The reference requires attainment. The original epigraph is preserved.
-- Prove a no-worse point exists with the same schedule before requiring
-- tightness in the comparison. Values on all tight points are literal.
def tight (x : Plan p) (u : ℝ) := ∃ r, x.robotArrival r (last p.shelves) = u
theorem lower (d : Input p) (ok : legal d) (x : Plan p) (u : ℝ)
    (h : (numbered p).feasible d (x,u)) :
    ∃ v : ℝ, v ≤ u ∧ (model p).feasible d (clean x,v) := by
  obtain ⟨a,b,c,e,f,g⟩ := forward d ok x u h
  have ne : (Finset.univ : Finset (Robot p)).Nonempty := ⟨⟨0,ok.1⟩,Finset.mem_univ _⟩
  obtain ⟨r,_,m⟩ := Finset.exists_max_image Finset.univ (fun r : Robot p => x.robotArrival r (last p.shelves)) ne
  refine ⟨_,g r,a,b,?_,?_,?_,?_,r,finish x r⟩
  · intro t
    exact projectPath _ _ _ (embedPath _ _ _ ok.2.1 (c t))
  · intro t
    exact projectPath _ _ _ (embedPath _ _ _ ok.2.1 (e t))
  · intro t
    exact projectPath _ _ _ (embedPath _ _ _ ok.2.2.1 (f t))
  · intro t
    rw [finish]
    exact m t (Finset.mem_univ _)
theorem tighten (d : Input p) (ok : legal d) (x : Plan p) (u : ℝ)
    (h : (numbered p).feasible d (x,u)) :
    ∃ v : ℝ, v ≤ u ∧ tight x v ∧ (numbered p).feasible d (x,v) := by
  obtain ⟨v,le,hy⟩ := lower d ok x u h
  obtain ⟨_,b,_,_,_,ub,r,e⟩ := hy
  rw [finish] at e
  refine ⟨v,le,⟨r,e⟩,?_⟩
  dsimp only [numbered] at h ⊢
  rcases h with ⟨a,c,d,f,g,i,j,k,l,m,n,o,q,s,t,w,z,il,ol,_⟩
  refine ⟨a,c,d,f,g,i,j,k,l,m,n,o,q,s,t,w,z,il,ol,(b.1 r _).1.trans (ub r),?_⟩
  intro t
  simpa only [finish] using ub t
def refGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {model p with accepts := legal, observe := fun _ y => clean y.1}
def candGraph (p : Parameter) : ModelJudge.Model (Input p) (Plan p) (Value p) :=
  {numbered p with
    accepts := legal
    observe := fun _ y => clean y.1
    feasible := fun d y => (numbered p).feasible d y ∧ tight y.1 y.2}
theorem operational (p : Parameter) : Equivalent (refGraph p) (candGraph p) := by
  refine equivalentOfTransfers rfl ?_ ?_
  · rintro d ok ⟨x,u⟩ h
    have q := backward d ok x u h
    obtain ⟨_,_,_,_,_,_,r,e⟩ := h
    exact ⟨(clean x,u),⟨q,r,(finish x r).trans e⟩,undo x,rfl⟩
  · rintro d ok ⟨x,u⟩ ⟨h,r,he⟩
    obtain ⟨v,le,hy⟩ := lower d ok x u h
    have b := hy.2.2.2.2.2.1 r
    change x.robotArrival r (last p.shelves) = u at he
    rw [finish,he] at b
    have eq := le_antisymm le b
    subst v
    exact ⟨(clean x,u),hy,undo x,rfl⟩

abbrev sample : Parameter := ⟨1,0,0,0,0⟩
def d0 : Input sample := ⟨1,fun _ _ => 0,fun _ _ => 0,fun _ => 1,fun _ => 1,1,1,fun _ _ => 0,
  fun _ _ => 0,fun _ _ => 1,fun _ _ => 1,1,2,2,fun _ _ => 2,fun _ _ => 2,
  fun _ => 2,2,fun _ _ => false,fun _ _ => false⟩
def x0 : Plan sample := ⟨fun _ => 0,fun _ _ => false,fun _ _ => false,fun _ _ _ => 0,
  fun _ _ _ => false,fun _ => ⟨fun a b => decide (a.val < b.val),Fin.val⟩,
  fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ _ => 1,fun _ _ => 1,fun _ _ => 0⟩
theorem separation : ¬ ∀ p, Equivalent (model p) (submitted p) := by
  intro h
  refine candOnly (a:=model sample) (b:=submitted sample) d0 (x0,2) (by exact Nat.zero_lt_one) ?_ ?_ (h sample)
  · dsimp only [submitted,sample,x0,d0]
    simp only [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
    norm_num [Fin.ext_iff,Fin.val_succ]
  · rintro ⟨⟨y,v⟩,hy,hp,hv⟩
    change y = x0 at hp
    change v = 2 at hv
    subst y v
    obtain ⟨r,e⟩ := hy.2.2.2.2.2.2
    norm_num [x0] at e
-- The public implementation also checks r = q. There is no service loop
-- in the draft, which explicitly quantifies over r ≠ q. A too-small
-- allowance can separate the two even with all indices and times fixed.
abbrev pair : Parameter := ⟨1,1,1,1,1⟩
def d1 : Input pair := ⟨1,fun _ _ => 1,fun _ _ => 1,fun _ => 1,fun _ => 1,1,1,fun _ _ => 1,
  fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,2,3,3,fun _ _ => 10,fun _ _ => 10,
  fun _ => 10,1,fun _ _ => false,fun _ _ => false⟩
def path : Path 1 := ⟨fun i j => decide ((i.val = 1 ∧ j.val = 0) ∨ (i.val = 0 ∧ j.val = 2)),
  fun i => if i.val=1 then 0 else if i.val=0 then 1 else 2⟩
def x1 : Plan pair := ⟨fun _ => 0,fun _ _ => true,fun _ _ => true,fun _ _ _ => 1,
  fun _ _ _ => true,fun _ => path,fun _ => path,fun _ => path,
  fun _ j => if j.val=2 then 4 else 1,fun _ j => if j.val=2 then 4 else 1,fun _ _ => 1⟩
theorem selfExample : (numbered pair).feasible d1 (x1,4) ∧ tight x1 4 ∧
    ¬ (model pair).feasible d1 (x1,4) := by
  refine ⟨?_,⟨0,by norm_num [x1,last,pair]⟩,?_⟩
  · dsimp only [numbered,pair,x1,d1,path]
    simp only [Fin.forall_fin_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
    norm_num [Fin.ext_iff,Fin.val_succ]
  · intro h
    have bad := h.2.1.2.2.2.2.2.2 0 0 0
    norm_num [duration,pair,Product,x1,path,d1,actual,bit,Fin.sum_univ_succ] at bad

end
end PickFinish
#print axioms PickFinish.projectPath
#print axioms PickFinish.embedPath
#print axioms PickFinish.pickerLabels
#print axioms PickFinish.orderLabels
#print axioms PickFinish.diag
#print axioms PickFinish.forward
#print axioms PickFinish.backward
#print axioms PickFinish.lower
#print axioms PickFinish.tighten
#print axioms PickFinish.operational
#print axioms PickFinish.selfExample
#print axioms PickFinish.separation
