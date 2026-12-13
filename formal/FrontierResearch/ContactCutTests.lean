import FrontierResearch.ContactCutChain

namespace FrontierResearch.Contact.Cut
open Ty

/-- A replacement changes the weight of its parent. Keeping only the
pre-substitution weight loses the root of the result. -/
theorem bothSidesMatter :
    let b := arr (.ref 0) (.atom 1)
    let u := arr (.atom 2) (.atom 3)
    mass b = 48 ∧ mass (openAt u 0 b) = 1176 ∧
    shrink 2 9 [48] (openAt u 0 b) ≠
      openAt (shrink 2 9 [48] u) 0 (shrink 2 9 [48] b) ∧
    shrink 2 9 [48,1176] (openAt u 0 b) =
      openAt (shrink 2 9 [48,1176] u) 0 (shrink 2 9 [48,1176] b) := by
  decide

/-- Here we deliberately protect two layers at order two. An inner
universal loses its use, while the live outer binder must survive. -/
theorem buriedBinder :
    let a := all (arr (.ref 0) (arr (.atom 1) (all (arr (.ref 0) (.atom 1)))))
    Trim 2 a ∧
    shrink 2 9 (layers 2 a) a = all (arr (.ref 0) (arr (.atom 1) (.atom 9))) := by
  refine ⟨?_,rfl⟩
  simp only [Trim]
  decide

/-- The intermediate root weighs 1176. The common endpoint list
omits it, so only the private cut can be used at this stage. -/
theorem middleOmitted :
    let u := arr (.atom 1) (.atom 1)
    let a := all (all (arr (.ref 1) (.ref 0)))
    let b := all (arr u (.ref 0))
    let c := arr u u
    let L := layers 1 a ++ layers 1 c
    L = [48,2304] ∧ mass b = 1176 ∧
    shrink 2 9 L b ≠ b ∧ interim 2 9 L b = b ∧
    shrink 2 9 L a = a ∧ shrink 2 9 L c = c := by
  decide

end FrontierResearch.Contact.Cut
