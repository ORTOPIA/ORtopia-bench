import Upgrade

noncomputable section
open Classical WholeReference
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
namespace R15
set_option linter.unusedVariables false
set_option maxRecDepth 5800
set_option maxHeartbeats 9600000
variable {p : GParam}
open Road
def compact (x : Fleet p) : Plan p :=
  fun k => if h : k.val < x.m then some (vehicle x ⟨k.val,h⟩) else none
def UsedFirst (x : Plan p) : Prop :=
  ∀ i j, (x i).isSome = true → j < i → (x j).isSome = true
def ix (x : Fleet p) (i : Fin x.m) : Fin p.vehicles :=
  ⟨i.val,i.isLt.trans_le (Road.bound x)⟩
lemma atIndex (x : Fleet p) (i : Fin x.m) : compact x (ix x i) = some (vehicle x i) := by
  simp [compact,ix,i.isLt]
lemma prior (x : Fleet p) : UsedFirst (compact x) := by
  intro i j e hj
  have hi : i.val < x.m := by
    by_contra h; simp [compact,h] at e
  simp [compact,lt_trans (show j.val < i.val from hj) hi]
lemma aggregate {α : Type} [AddCommMonoid α] (x : Fleet p) (f : Route p → α) :
    (∑ k, match compact x k with | none => 0 | some r => f r) =
    ∑ k, match x.plan k with | none => 0 | some r => f r := by
  refine Eq.trans ?_ (overFleet x f)
  symm
  have injx : Function.Injective (ix x) := fun _ _ e => Fin.ext (congrArg (fun s : Fin p.vehicles => s.val) e)
  apply Fintype.sum_of_injective _ injx
  · intro k hn
    have g : ¬k.val < x.m := fun h => hn ⟨⟨_,h⟩,rfl⟩
    simp [compact,g]
  · intro i
    rw [atIndex]
lemma counts (x : Fleet p) (j : Req p) :
    countAt (compact x) j = countAt x.plan j := aggregate x (fun r => if served r j then 1 else (0:ℕ))
lemma packs (d : Input p) (x : Fleet p) (h : (model p).feasible d x.plan) :
    (model p).feasible d (compact x) ∧ (model p).value d (compact x) = (model p).value d x.plan := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro k r e
    unfold compact at e
    split at e
    · rename_i hi
      cases e
      exact h.1 _ _ (getRoute _ (x.index ⟨k.val,hi⟩))
    · contradiction
  · intro j; rw [counts]; exact h.2 j
  · dsimp only [model]
    simp only [counts]
    exact congrArg (_ - ·) (aggregate x (fun r => d.timeRate*r.returnTime + d.fixedCost))
theorem compressed (p : GParam) : PlanGraph.Equivalent (model p) (original p) ∧
    ∀ (d : GInput p), (model p).accepts d → ∀ (x : Plan p), (model p).feasible d x →
      ∃ y : Plan p, UsedFirst y ∧ (model p).feasible d y ∧
        (model p).value d y = (model p).value d x ∧
        ∀ i, y (ix (Road.encode x) i) = x (name (Road.encode x) i) := by
  refine ⟨effective p,?_⟩
  intro d _ x hx
  let a := Road.encode x
  obtain ⟨w,c⟩ := packs d a hx
  refine ⟨compact a,prior a,w,c,?_⟩
  intro i
  exact (atIndex a i).trans (getRoute x (a.index i)).symm

-- Separate exactly one symmetry-breaking condition from the frozen submission.
def rows (d : GInput p) (x : GPlan p) : Prop :=
  (∀ v155 : (Fin (WholeReference.Parameter.requests p)), ((∑ v160 : (Fin (WholeReference.Parameter.vehicles p)), (Option.elim (x v160) ((0) : (Nat)) (fun v171 : (WholeReference.Route p) => (if (((WholeReference.Site.pickup v155) : (WholeReference.Site p)) ∈ (List.map (fun v182 : ((WholeReference.Site p) × (ℝ)) => (Prod.fst v182)) ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v171) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v171)) :: (List.nil)))))) then ((1) : (Nat)) else ((0) : (Nat)))))) ≤ (1))) ∧
  (∀ v222 : (Fin (WholeReference.Parameter.vehicles p)), (Option.elim (x v222) (True) (fun v231 : (WholeReference.Route p) => ((List.Nodup (List.map (fun v237 : ((WholeReference.Site p) × (ℝ)) => (Prod.fst v237)) ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v231) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v231)) :: (List.nil)))))) ∧ (∀ v270 : (Fin (WholeReference.Parameter.requests p)), ((((WholeReference.Site.pickup v270) : (WholeReference.Site p)) ∈ (List.map (fun v282 : ((WholeReference.Site p) × (ℝ)) => (Prod.fst v282)) ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v231) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v231)) :: (List.nil)))))) ↔ (((WholeReference.Site.drop v270) : (WholeReference.Site p)) ∈ (List.map (fun v322 : ((WholeReference.Site p) × (ℝ)) => (Prod.fst v322)) ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v231) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v231)) :: (List.nil)))))))) ∧ ((List.length (WholeReference.Route.stops v231)) = ((2) * (∑ v361 : (Fin (WholeReference.Parameter.requests p)), (if (((WholeReference.Site.pickup v361) : (WholeReference.Site p)) ∈ (List.map (fun v373 : ((WholeReference.Site p) × (ℝ)) => (Prod.fst v373)) ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v231) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v231)) :: (List.nil)))))) then ((1) : (Nat)) else ((0) : (Nat)))))))))) ∧
  (∀ v412 : (Fin (WholeReference.Parameter.vehicles p)), (Option.elim (x v412) (True) (fun v421 : (WholeReference.Route p) => (∀ v424 : (Fin (WholeReference.Parameter.requests p)), ((((WholeReference.Site.pickup v424) : (WholeReference.Site p)) ∈ (List.map (fun v436 : ((WholeReference.Site p) × (ℝ)) => (Prod.fst v436)) ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v421) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v421)) :: (List.nil)))))) → (∃ v469 : (Fin (List.length ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v421) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v421)) :: (List.nil)))))), (∃ v498 : (Fin (List.length ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v421) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v421)) :: (List.nil)))))), ((v469 < v498) ∧ ((Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v421) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v421)) :: (List.nil)))) v469)) = ((WholeReference.Site.pickup v424) : (WholeReference.Site p))) ∧ ((Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v421) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v421)) :: (List.nil)))) v498)) = ((WholeReference.Site.drop v424) : (WholeReference.Site p))))))))))) ∧
  (∀ v601 : (Fin (WholeReference.Parameter.vehicles p)), (Option.elim (x v601) (True) (fun v610 : (WholeReference.Route p) => (∀ v613 : (Fin (List.length ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v610) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v610)) :: (List.nil)))))), ((((WholeReference.Input.early d) (Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v610) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v610)) :: (List.nil)))) v613))) ≤ (Prod.snd (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v610) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v610)) :: (List.nil)))) v613))) ∧ ((Prod.snd (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v610) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v610)) :: (List.nil)))) v613)) ≤ ((WholeReference.Input.late d) (Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v610) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v610)) :: (List.nil)))) v613))))))))) ∧
  (∀ v767 : (Fin (WholeReference.Parameter.vehicles p)), (Option.elim (x v767) (True) (fun v776 : (WholeReference.Route p) => (((- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p)))) + ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p)))) = (0))))) ∧
  (∀ v797 : (Fin (WholeReference.Parameter.vehicles p)), (Option.elim (x v797) (True) (fun v806 : (WholeReference.Route p) => (∀ v809 : (Fin (List.length ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v806) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v806)) :: (List.nil)))))), (∀ v838 : (Fin (List.length ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v806) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v806)) :: (List.nil)))))), (((Fin.val v838) = (Nat.succ (Fin.val v809))) → (((Prod.snd (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v806) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v806)) :: (List.nil)))) v838)) ≥ ((Prod.snd (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v806) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v806)) :: (List.nil)))) v809)) + ((WholeReference.Input.service d) (Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v806) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v806)) :: (List.nil)))) v809))))) ∧ ((((((WholeReference.Input.speed d) (0)) * (Prod.snd (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v806) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v806)) :: (List.nil)))) v838))) + (∑ v1004 : (Fin (6)), ((((WholeReference.Input.speed d) (Fin.succ v1004)) - ((WholeReference.Input.speed d) (Fin.castSucc v1004))) * (max ((0) : (ℝ)) ((Prod.snd (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v806) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v806)) :: (List.nil)))) v838)) - ((WholeReference.Input.changeTime d) v1004)))))) - ((((WholeReference.Input.speed d) (0)) * ((Prod.snd (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v806) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v806)) :: (List.nil)))) v809)) + ((WholeReference.Input.service d) (Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v806) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v806)) :: (List.nil)))) v809))))) + (∑ v1125 : (Fin (6)), ((((WholeReference.Input.speed d) (Fin.succ v1125)) - ((WholeReference.Input.speed d) (Fin.castSucc v1125))) * (max ((0) : (ℝ)) (((Prod.snd (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v806) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v806)) :: (List.nil)))) v809)) + ((WholeReference.Input.service d) (Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v806) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v806)) :: (List.nil)))) v809)))) - ((WholeReference.Input.changeTime d) v1125))))))) ≥ ((WholeReference.Input.distance d) (Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v806) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v806)) :: (List.nil)))) v809)) (Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v806) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v806)) :: (List.nil)))) v838))))))))))) ∧
  (∀ v1272 : (Fin (WholeReference.Parameter.vehicles p)), (Option.elim (x v1272) (True) (fun v1281 : (WholeReference.Route p) => (∀ v1284 : (Fin (List.length ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v1281) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v1281)) :: (List.nil)))))), ((((0) ≤ (∑ v1317 : (Fin (List.length ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v1281) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v1281)) :: (List.nil)))))), (if (v1317 ≤ v1284) then (∑ v1350 : (Fin (WholeReference.Parameter.requests p)), (if ((Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v1281) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v1281)) :: (List.nil)))) v1317)) = ((WholeReference.Site.pickup v1350) : (WholeReference.Site p))) then ((WholeReference.Input.quantity d) v1350) else (if ((Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v1281) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v1281)) :: (List.nil)))) v1317)) = ((WholeReference.Site.drop v1350) : (WholeReference.Site p))) then (- ((WholeReference.Input.quantity d) v1350)) else ((0) : (ℝ))))) else ((0) : (ℝ))))) ∧ ((∑ v1442 : (Fin (List.length ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v1281) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v1281)) :: (List.nil)))))), (if (v1442 ≤ v1284) then (∑ v1475 : (Fin (WholeReference.Parameter.requests p)), (if ((Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v1281) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v1281)) :: (List.nil)))) v1442)) = ((WholeReference.Site.pickup v1475) : (WholeReference.Site p))) then ((WholeReference.Input.quantity d) v1475) else (if ((Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v1281) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v1281)) :: (List.nil)))) v1442)) = ((WholeReference.Site.drop v1475) : (WholeReference.Site p))) then (- ((WholeReference.Input.quantity d) v1475)) else ((0) : (ℝ))))) else ((0) : (ℝ)))) ≤ (WholeReference.Input.capacity d))) ∧ ((((Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v1281) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v1281)) :: (List.nil)))) v1284)) = ((WholeReference.Site.source) : (WholeReference.Site p))) ∨ ((Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v1281) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v1281)) :: (List.nil)))) v1284)) = ((WholeReference.Site.sink) : (WholeReference.Site p)))) → ((∑ v1639 : (Fin (List.length ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v1281) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v1281)) :: (List.nil)))))), (if (v1639 ≤ v1284) then (∑ v1672 : (Fin (WholeReference.Parameter.requests p)), (if ((Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v1281) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v1281)) :: (List.nil)))) v1639)) = ((WholeReference.Site.pickup v1672) : (WholeReference.Site p))) then ((WholeReference.Input.quantity d) v1672) else (if ((Prod.fst (List.get ((Prod.mk ((WholeReference.Site.source) : (WholeReference.Site p)) (- ((WholeReference.Input.service d) ((WholeReference.Site.source) : (WholeReference.Site p))))) :: ((WholeReference.Route.stops v1281) ++ ((Prod.mk ((WholeReference.Site.sink) : (WholeReference.Site p)) (WholeReference.Route.returnTime v1281)) :: (List.nil)))) v1639)) = ((WholeReference.Site.drop v1672) : (WholeReference.Site p))) then (- ((WholeReference.Input.quantity d) v1672)) else ((0) : (ℝ))))) else ((0) : (ℝ)))) = (0))))))))
lemma verbatim (d : GInput p) (x : GPlan p) :
    (submitted p).feasible d x ↔ ((((∑ v102 : (Fin (WholeReference.Parameter.vehicles p)), (if (Option.elim (x v102) (False) (fun v112 : (WholeReference.Route p) => (True))) then ((1) : (Nat)) else ((0) : (Nat)))) ≤ (WholeReference.Parameter.vehicles p)) ∧ (∀ v124 : (Fin (WholeReference.Parameter.vehicles p)), (∀ v128 : (Fin (WholeReference.Parameter.vehicles p)), (((Option.elim (x v124) (False) (fun v139 : (WholeReference.Route p) => (True))) ∧ (v128 < v124)) → (Option.elim (x v128) (False) (fun v151 : (WholeReference.Route p) => (True))))))) ∧ rows d x) := Iff.rfl
lemma uses (y : Option (Route p)) :
    y.elim False (fun _ => True) ↔ y.isSome = true := by
  cases y <;> simp
lemma word (d : GInput p) (x : GPlan p) :
    (submitted p).feasible d x ↔ UsedFirst x ∧ rows d x := by
  rw [verbatim]
  have limit : (∑ i,if (x i).elim False (fun _ => True) then (1:ℕ) else 0) ≤ p.vehicles := by
    have h : (∑ i, if (x i).elim False (fun _ => True) then (1:ℕ) else 0) ≤
        ∑ _ : Fin p.vehicles, (1:ℕ) := by
      apply Finset.sum_le_sum;intro i _;split <;> simp
    simpa using h
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨_,u⟩ i j h e
    exact (uses _).mp (u i j ⟨(uses _).mpr h,e⟩)
  · intro h
    exact ⟨limit,fun i j a => (uses _).mpr (h i j ((uses _).mp a.1) a.2)⟩

lemma noneSome {α : Type} [AddCommMonoid α] (x : Fleet p) (f : Route p → α) :
    (∑ k, Option.elim (compact x k) 0 f) =
    ∑ k, Option.elim (x.plan k) 0 f := by
  have h (a : Option (Route p)) : Option.elim a 0 f =
      match a with | none => 0 | some r => f r := by cases a <;> rfl
  simp only [h]
  exact aggregate x f
lemma allSome (x : Fleet p) (P : Route p → Prop) :
    (∀ k, Option.elim (compact x k) True P) ↔
      ∀ k, Option.elim (x.plan k) True P := by
  constructor
  · intro h k
    cases e : x.plan k with
    | none => trivial
    | some r =>
      obtain ⟨i,_,rfl⟩ := findRoute x e
      have a := h (ix x i)
      rw [atIndex] at a
      exact a
  · intro h k
    unfold compact
    split
    · rename_i e
      let i : Fin x.m := ⟨k.val,e⟩
      have h' := h (name x i)
      have w : x.plan (name x i) = some (vehicle x i) := getRoute _ _
      rw [w] at h'
      exact h'
    · trivial
lemma originalRows (d : GInput p) (x : Fleet p) :
    (submitted p).feasible d (compact x) ↔ rows d x.plan := by
  rw [word,and_iff_right (prior x)]
  unfold rows
  simp only [allSome,noneSome]
lemma originalScore (d : GInput p) (x : Fleet p) :
    (submitted p).value d (compact x) = (submitted p).value d x.plan := by
  dsimp only [submitted]
  exact noneSome x _
def released (p : GParam) := {submitted p with feasible := rows}
def indexed (p : GParam) : ModelJudge.Model (GInput p) (GPlan p) (GValue p) where
  Raw := fun _ => Fleet p
  accepts := (submitted p).accepts
  feasible := fun d a => (submitted p).feasible d (compact a)
  observe := fun _ a => a.plan
  value := fun d a => (submitted p).value d (compact a)
  sense := (submitted p).sense
lemma symmetry (p : GParam) : PlanGraph.Equivalent (released p) (indexed p) := by
  apply PlanGraph.equivalentOfTransfers
  · rfl
  · intro d _ x h
    exact ⟨Road.encode x,(originalRows d _).mpr h,rfl,originalScore d _⟩
  · intro d _ a h
    exact ⟨a.plan,(originalRows d _).mp h,rfl,(originalScore d _).symm⟩
theorem result (p : GParam) : PlanGraph.Equivalent (model p) (original p) ∧
    PlanGraph.Equivalent (released p) (indexed p) ∧
    (∀ d : GInput p, ∀ a : Fleet p,
      ((submitted p).feasible d (compact a) ↔ rows d a.plan) ∧
      (submitted p).value d (compact a) = (submitted p).value d a.plan) ∧
    (∀ d : GInput p, (model p).accepts d → ∀ x : Plan p, (model p).feasible d x →
      ∃ y : Plan p, UsedFirst y ∧ (model p).feasible d y ∧
        (model p).value d y = (model p).value d x ∧
        ∀ i, y (ix (Road.encode x) i) = x (name (Road.encode x) i)) :=
  ⟨effective p,symmetry p,fun d x => ⟨originalRows d x, originalScore d x⟩,(compressed p).2⟩
end R15
end
#check R15.result
#print axioms R15.result
