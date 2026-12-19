import Reference
namespace Probe
open Contract Pilot
abbrev p : Parameter := ⟨integers, 1, 1⟩
def d : Data p where
  member := fun _ _ => true
def x : Decision p where
  take := fun _ => 1
end Probe
