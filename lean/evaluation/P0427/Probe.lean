import Reference
namespace Probe
open Contract Pilot
abbrev p : Parameter := ⟨integers, 1, 1, 1, 1⟩
def d : Data p where
  member := fun _ _ => true
  dataValue := fun _ _ => 1
def x : Decision p where
  center := fun _ _ => 1
  weight := fun _ _ _ => 1
  chance := fun _ _ => 1
  loss := 1
end Probe
