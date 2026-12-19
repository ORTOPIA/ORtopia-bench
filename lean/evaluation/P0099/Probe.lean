import Reference
namespace Probe
open Contract Pilot
private theorem negDiff (a b : Int) : a - b ≤ 0 ↔ a ≤ b := by constructor <;> intro h <;> omega
private theorem posDiff (a b : Int) : 0 ≤ a - b ↔ b ≤ a := by constructor <;> intro h <;> omega
abbrev p : Parameter := ⟨integers, 1, 1, 1, negDiff, posDiff⟩
def d : Data p := ⟨fun _ => 1, fun _ => true, fun _ _ => 1, 1⟩
def x : Decision p := ⟨fun _ _ => 1, fun _ => 1, fun _ _ => 1⟩
end Probe
