import FrontierResearch.CutScale

namespace FrontierResearch.Cut
open Relation

/-- One visit to a closed region. Entry depends only on the incoming
state. Arbitrary private movement and branching are allowed. -/
structure Region (Q A : Type) where
  enter : Q → A
  move : A → A → Prop
  leave : A → Q → Prop
  accept : A → Prop

/-- The rest of the input can keep unlimited state between visits.
A continuation describes how a reply restores control. -/
structure Outside (Q B : Type) where
  start : B
  move : B → B → Prop
  call : B → Q → (Q → B) → Prop
  accept : B → Prop

inductive Point (Q A B : Type) where
  | home : B → Point Q A B
  | away : A → (Q → B) → Point Q A B

variable {Q A B : Type}

-- The relation points from a successor to its predecessor for Acc.
inductive Back (g : Region Q A) (c : Outside Q B) :
    Point Q A B → Point Q A B → Prop where
  | stay : c.move b d → Back g c (.home d) (.home b)
  | visit : c.call b i k → Back g c (.away (g.enter i) k) (.home b)
  | inside : g.move a z → Back g c (.away z k) (.away a k)
  | reply : g.leave a j → Back g c (.home (k j)) (.away a k)

def Terminates (g : Region Q A) (c : Outside Q B) :=
  Acc (Back g c) (.home c.start)

/-- Reach a local event in finitely many internal steps. -/
inductive To (g : Region Q A) (event : A → Prop) : A → Prop where
  | now : event a → To g event a
  | more : g.move a z → To g event z → To g event a

def Returns (g : Region Q A) (a : A) (j : Q) := To g (fun z => g.leave z j) a

def Ends (g : Region Q A) (a : A) := Acc (fun z t => g.move t z) a

variable {g : Region Q A} {c : Outside Q B} {k : Q → B}

theorem insideEnds (h : Acc (Back g c) (.away a k)) : Ends g a := by
  generalize e : Point.away a k = u at h
  induction h generalizing a with
  | intro u _ ih =>
    subst u
    exact Acc.intro _ (fun z p => ih _ (.inside p) rfl)

theorem crosses (h : Returns g a j) (k : Q → B) :
    TransGen (Back g c) (.home (k j)) (.away a k) := by
  induction h with
  | now e => exact .single (.reply e)
  | more e _ ih => exact .tail ih (.inside e)

theorem finish (h : Ends g a) (ok : ∀ j, Returns g a j → Acc (Back g c) (.home (k j))) :
    Acc (Back g c) (.away a k) := by
  induction h with
  | intro a _ ih =>
    refine Acc.intro _ ?_
    intro z e
    cases e with
    | reply v => exact ok _ (.now v)
    | inside v => exact ih _ v (fun _ w => ok _ (.more v w))

theorem shorten {R : X → X → Prop} (h : Acc (TransGen R) x) : Acc R x := by
  induction h with
  | intro v _ rec => exact Acc.intro _ (fun _ e => rec _ (.single e))

/-- The external evolution is unrestricted. Only a fresh visit needs
to forget local history. -/
theorem exchange {g' : Region Q A}
    (quiet : ∀ i, Ends g (g.enter i) → Ends g' (g'.enter i))
    (out : ∀ i j, Returns g' (g'.enter i) j → Returns g (g.enter i) j)
    (h : Acc (Back g c) (.home b)) : Acc (Back g' c) (.home b) := by
  have t := h.transGen
  clear h
  generalize e : Point.home b = v at t
  induction t generalizing b with
  | intro v all ih =>
    subst v
    refine Acc.intro _ ?_
    intro y p
    cases p with
    | stay f => exact ih _ (.single (.stay f)) rfl
    | @visit _ i k f =>
      have acc := all _ (.single (.visit f))
      apply finish (quiet i (insideEnds (shorten acc)))
      intro j z
      exact ih _ (.tail (crosses (out i j z) k) (.visit f)) rfl

end FrontierResearch.Cut
