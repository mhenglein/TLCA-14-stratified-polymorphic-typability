import FrontierResearch.Paint

namespace FrontierResearch
open Ty Layout

/-- All data selected at one syntax node are in a single bounded letter. -/
theorem chooseColour (p : Reduced n Γ t b q) (h : Clean (.scope 0) Γ) (m : TrimEnv n Γ)
    (r : Palette z σ) :
    ∃ (a : Ty) (c : Colour) (τ : Nat → Ty), Core n Γ t a ∧ c.fits n ∧
      Palette (z+c.up.length) τ ∧ Γ.map (sub τ) = Γ.map (sub σ) ∧
      ∀ {X : Type} (f : X → Ty) (E : List X) (v y : X),
        E.map f = Γ.map (sub σ) → f v = a.sub τ → f y = b.sub σ →
        (c.place z E v y).Real f := by
  obtain ⟨a,s,j,k,l,o,g,jb,kb⟩ := boundedBlock p h m
  have ca := l.reduced.forget.closed h
  have ma := l.reduced.trim m
  obtain ⟨cs,ms⟩ := o.keep ca ma
  obtain ⟨τ,ps,len,range,env,ok,w⟩ := g.paint cs ms r
  have fτ := range.proper (n := n)
  obtain ⟨ds,dlen,dok,v⟩ := (o.rename fτ).paint (subScope ca fτ) (subTrim ma fτ)
  refine ⟨a,⟨ps,ds⟩,τ,l,⟨⟨by rwa [len],ok⟩,⟨by rwa [dlen],dok⟩⟩,?_,env,?_⟩
  · simpa only [len] using range
  · intro X f E u y e i j
    simp only [Colour.place,realHide,realPair]
    refine ⟨s.sub τ,?_,?_⟩
    · apply v
      · exact i
      · rfl
    · apply w
      · simp only [List.map_map,Function.comp_def,add_some,e]
      · rfl
      · exact j

/-- Exactly one letter at each occurrence. The tree and indices are fixed
by erasure. No cross-node links are supplied by a colouring. -/
inductive Coloured where
  | var (i : Nat) (c : Colour)
  | lam (p : Coloured) (c : Colour)
  | app (p q : Coloured) (c : Colour)
  deriving DecidableEq

namespace Coloured

def erase : Coloured → Term
  | .var i _ => .var i
  | .lam p _ => .lam p.erase
  | .app p q _ => .app p.erase q.erase

def fits (n : Nat) : Coloured → Prop
  | .var _ c => c.fits n
  | .lam p c => c.fits n ∧ p.fits n
  | .app p q c => c.fits n ∧ p.fits n ∧ q.fits n

abbrev lift3 {X : Type} (x : X) := some (some (some x))

/-- A fixed translation of coloured syntax to arcs. Three private
vertices per abstraction or application suffice outside the letters. -/
def draw {X : Type} (z : Nat) (E : List X) (y : X) : Coloured → Layout X
  | .var i c =>
    match E[i]? with
    | none => tag y (.box y)
    | some v => c.place z E v y
  | .lam p c => hide (hide (hide (
      test (.scope 0) (some (some none)) ⊗ₗ
      tag none (.fork (some (some none)) (some none)) ⊗ₗ
      draw (z+c.up.length) (some (some none) :: E.map lift3) (some none) p ⊗ₗ
      c.place z (E.map lift3) none (lift3 y))))
  | .app p q c => hide (hide (hide (
      tag (some (some none)) (.fork (some none) none) ⊗ₗ
      draw (z+c.up.length) (E.map lift3) (some (some none)) p ⊗ₗ
      draw (z+c.up.length) (E.map lift3) (some none) q ⊗ₗ
      c.place z (E.map lift3) none (lift3 y))))

variable {X : Type} {f : X → Ty} {E : List X} {y : X}

theorem read (v : fits n p) (r : (draw z E y p).Real f) :
    Deriv n (E.map f) p.erase (f y) := by
  induction p generalizing X z with
  | var i c =>
    rw [draw] at r
    split at r
    · simp only [realTag,Tag.read] at r
      have := congrArg sizeOf r
      simp at this
    · rename_i v' e
      exact Colour.read v r (.var (by simp [e]))
  | lam p c ih =>
    simp only [draw,realHide,realPair,realTest,realTag,Tag.read,add_none,add_some] at r
    obtain ⟨a,b,w,cl,k,d,g⟩ := r
    have j := ih v.2 d
    have h := Colour.read (t := p.erase.lam) v.1 g
    simp only [List.map_cons,List.map_map,Function.comp_def,lift3,add_none,add_some,k] at j h
    exact h (.lam cl j)
  | app p q c i j =>
    simp only [draw,realHide,realPair,realTag,Tag.read,add_none,add_some] at r
    obtain ⟨a,b,w,k,d,g,s⟩ := r
    have l := i v.2.1 d
    have u := j v.2.2 g
    have h := Colour.read (t := .app p.erase q.erase) v.1 s
    simp only [List.map_map,Function.comp_def,lift3,add_none,add_some,k] at l u h
    exact h (.app l u)

end Coloured
end FrontierResearch
