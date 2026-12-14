import FrontierResearch.CutVisits

namespace FrontierResearch.Cut

variable {Q A B : Type}

inductive Success (g : Region Q A) (c : Outside Q B) : Point Q A B → Prop where
  | here : c.accept b → Success g c (.home b)
  | there : g.accept a → Success g c (.away a k)
  | before : Back g c u t → Success g c u → Success g c t

def May (g : Region Q A) (c : Outside Q B) := Success g c (.home c.start)

variable {g g' : Region Q A} {c : Outside Q B} {k : Q → B}

theorem localWin (h : To g g.accept a) : Success g c (.away a k) := by
  induction h with
  | now e => exact .there e
  | more e _ ih => exact .before (.inside e) ih

theorem returned (h : Returns g a j) (p : Success g c (.home (k j))) :
    Success g c (.away a k) := by
  induction h with
  | now e => exact .before (.reply e) p
  | more e _ ih => exact .before (.inside e) ih

def Restore (g g' : Region Q A) (c : Outside Q B) : Point Q A B → Prop
  | .home b => Success g' c (.home b)
  | .away a k => To g g.accept a ∨ ∃ j, Returns g a j ∧ Success g' c (.home (k j))

theorem reach (yes : ∀ i, To g g.accept (g.enter i) → To g' g'.accept (g'.enter i))
    (out : ∀ i j, Returns g (g.enter i) j → Returns g' (g'.enter i) j)
    (h : Success g c p) : Restore g g' c p := by
  induction h with
  | here a => exact Success.here a
  | there a => exact Or.inl (To.now a)
  | before move _ ih =>
    cases move with
    | stay v => exact Success.before (.stay v) ih
    | reply v => exact Or.inr ⟨_,.now v,ih⟩
    | inside v =>
      rcases ih with z | ⟨j,e,b⟩
      · exact Or.inl (.more v z)
      · exact Or.inr ⟨j,.more v e,b⟩
    | visit v =>
      apply Success.before (.visit v)
      rcases ih with z | ⟨j,e,b⟩
      · exact localWin (yes _ z)
      · exact returned (out _ j e) b

inductive Mode where
  | terminate
  | accept

def observe (g : Region Q A) (c : Outside Q B) : Mode → Prop
  | .terminate => Terminates g c
  | .accept => May g c

/-- At each entry record one bit for the chosen observation, and
the set of all possible replies. -/
def fact (g : Region Q A) (m : Mode) : Q × Option Q → Prop
  | (i,none) => match m with
    | .terminate => Ends g (g.enter i)
    | .accept => To g g.accept (g.enter i)
  | (i,some j) => Returns g (g.enter i) j

theorem replace (e : ∀ z, fact g m z ↔ fact g' m z)
    (h : observe g c m) : observe g' c m := by
  cases m with
  | terminate =>
    exact exchange (fun i => (e (i,none)).mp) (fun i j => (e (i,some j)).mpr) h
  | accept =>
    exact reach (c := c) (g := g) (g' := g') (p := .home c.start)
      (fun i => (e (i,none)).mp) (fun i j => (e (i,some j)).mp) h

end FrontierResearch.Cut
