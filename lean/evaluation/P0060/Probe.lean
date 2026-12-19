import Reference
namespace Probe
open Contract Pilot
abbrev p : Parameter := ⟨integers, 1, 1, 1⟩
def d : Data p := ⟨fun _ => 1, fun _ => 1, fun _ _ => 0, 1, 1, fun _ _ => true,
  fun _ _ => 0, fun _ _ _ => 1, fun _ _ _ => 0, fun _ _ _ => 0⟩
def x : Decision p := ⟨fun _ => 1, 0, fun _ => 1⟩
end Probe
