import Reference
namespace Probe
open Contract Pilot
abbrev p : Parameter := ⟨integers, 1, 1, 1⟩
def d : Data p where
  demand := fun _ => 1
  price := fun _ => 1
  fixed := fun _ => 1
  capacity := fun _ => 1
  allowed := fun _ _ => true
  uses := fun _ _ => true
def x : Decision p where
  take := fun _ _ => 1
  opened := fun _ => 1
end Probe
