import FrontierResearch.ContactWidth
import FrontierResearch.ContactCostTree

namespace FrontierResearch.Contact.Local

theorem branching (n : Nat) : Branching n (blockLimit n + 1) (Width n) :=
  fun h e => nextWidth h e

theorem entryBound (a : launch n t = some s) :
    entries n [start n s] ≤ tree (blockLimit n + 1) (layersBound n t s) := by
  simpa using treeBound (branching n) (xs := [start n s])
    (by simpa using launchWidth a) (depthBound a)

theorem entrySize (a : launch n t = some s) :
    entries n [start n s] ≤ tree (blockLimit n + 1) (ceiling n (nodes t)) := by
  simpa using treeBound (branching n) (xs := [start n s])
    (by simpa using launchWidth a) (Nat.le_trans (depthBound a) (sizeBound a))

/-- At most three replies. The geometric bound includes the last
incoming layer even when the implementation returns early. -/
theorem entriesTwo (a : launch 2 t = some s) :
    1 + 2 * entries 2 [start 2 s] ≤ 3^((12*nodes t-2)*10^((5*nodes t-1)/2)+1) := by
  rw [show 3 = 2+1 by rfl,geometric]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  simpa only [ceiling,show Walk.callMarks 2 = 1 from rfl,Nat.mul_one,blockLimit] using entrySize a

end FrontierResearch.Contact.Local
