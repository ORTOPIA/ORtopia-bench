import Reference
namespace Probe
open Contract Pilot
abbrev p : Parameter := ⟨integers, 1, 1, 1, 1, 1, 1⟩
def d : Data p where
  cancelFee := fun _ => 1
  pathFee := fun _ _ => 1
  flightHit := fun _ _ => 1
  maintHit := fun _ _ => 1
  restHit := fun _ _ => 1
  needs := fun _ _ => true
  usage := fun _ _ => 1
  capacity := fun _ => 1
def x : Decision p where
  assign := fun _ _ => 1
  cancel := fun _ => 1
end Probe
