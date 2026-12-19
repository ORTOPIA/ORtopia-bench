import Reference
namespace Supplemental
open Contract Pilot
abbrev p : Parameter := ⟨integers,1,1,1⟩
-- One item of size two. A relaxation bound of zero cannot cover its load.
def d : Data p := ⟨fun _ _=>2,fun _=>1,fun _=>0,fun _ _=>0,fun _=>1,fun _ _=>0,1,False⟩
def writtenInput (v : Data p) := (∀ i s, 0 ≤ v.size i s) ∧ (∀ j, 0 ≤ v.capacity j) ∧
  (∀ s, 0 ≤ v.prob s) ∧ sum p.s v.prob=1 ∧ 0≤v.epsilon ∧ v.epsilon≤1
theorem certificate : writtenInput d ∧ ¬ (Reference.model p).accepts d ∧
    ¬ (sum 1 (fun i=>d.size i 0)≤d.bigM 0 0) := by
  refine ⟨⟨fun _ _=>(by decide : (0:Int)≤2),fun _=>(by decide : (0:Int)≤1),fun _=>(by decide : (0:Int)≤1),by decide,by decide,by decide⟩,fun h=>h.1,by decide⟩
#print axioms certificate
end Supplemental
