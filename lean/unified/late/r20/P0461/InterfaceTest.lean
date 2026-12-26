import Submission
open WholeReference
noncomputable section
set_option autoImplicit false
abbrev exampleP : Parameter := ⟨4,5,3,Nat,Unit,Unit,⊤⟩
def thirdVehicle : Vehicle exampleP := (2 : Fin 3)
theorem beyondTwoWaves (d : Input exampleP) (a b c : Order exampleP) :
    finalIndex {d with history := fun _ => [a,b,c]} () = 4 := rfl
theorem noArrivals {p : Parameter} (d : Input p) (ω : p.Sample) :
    finalIndex {d with history := fun _ => []} ω = 1 := rfl
theorem oneDelivery {p : Parameter} (d : Input p) (i : Order p) (t : ℝ) :
    delay d t [i] = max 0 (t-i.placed-d.promise) := by rw [delay]
theorem threeOrders {p : Parameter} (d : Input p) (i j k : Order p) (t : ℝ) :
    delay d t [i,j,k] = max 0 (t-i.placed-d.promise) +
      delay d (t + d.drive (some i) (some j)) [j,k] := by rw [delay]
theorem objective {p : Parameter} (d : Input p) (π : Plan p) :
    (model p).value d π = (submitted p).value d π := rfl
end
