-- P0497. Negative initial stock was the old witness. In the new two-day
-- contract it is ruled out by levelBounds. Derive all redundant stock rows.
theorem initialStock (d : Input p) (i : Fin p.points) :
    0 < d.initial i ∧ d.initial i < d.capacity i := by
  obtain ⟨a,b,c,_,e,_⟩ := d.levelBounds i
  exact ⟨a,by linarith⟩

theorem pickupPositive (d : Input p) (x : Plan p) (t : Bool) (i : Fin p.points) :
    0 < WasteTwoDay.pickup d x t i := by
  obtain ⟨a,b,c,e,f,_⟩ := d.levelBounds i
  cases t <;> cases h : x.high false i <;> cases k : x.high true i <;>
    simp [WasteTwoDay.pickup,WasteTwoDay.target,h,k] <;> linarith

def rows (d : Input p) (x : Plan p) := WasteTwoDay.feasible d x ∧
  (∀ i, 0 < d.initial i ∧ d.initial i < d.capacity i) ∧
  (∀ t i, 0 < WasteTwoDay.pickup d x t i)
theorem rowGold (d : Input p) (x : Plan p) (_ : (model p).accepts d) :
    (model p).feasible d x ↔ rows d x :=
  ⟨fun h => ⟨h,initialStock d,pickupPositive d x⟩,fun h => h.1⟩

def score (d : Input p) (x : Plan p) :=
  WasteTwoDay.routing d x + WasteTwoDay.routeFailure d x + WasteTwoDay.overflow d x
theorem scoreGold (d : Input p) (x : Plan p) (_ : (model p).accepts d) :
    (model p).value d x = score d x := add_right_comm _ _ _
