import FrontierResearch.LocalBuild
namespace FrontierResearch
open Layout Ty Pattern

structure Colour where
  up : List Pattern
  down : List Pattern
  deriving DecidableEq

def Fits (n : Nat) (ps : List Pattern) :=
  ps.length ≤ blockLimit n ∧ ∀ p ∈ ps, p.small n

def Colour.fits (n : Nat) (c : Colour) := Fits n c.up ∧ Fits n c.down

/-- Splits are read from inside to outside. -/
def splits {X : Type} (a b : X) : List Pattern → Layout X
  | [] => tie a b
  | p :: ps => hide (hide (hide (
      tag (some (some (some a))) (.box (some (some none))) ⊗ₗ
      test (.scope 0) (some none) ⊗ₗ
      place (.scope 0) 0 (some none) (some (some none)) none p ⊗ₗ
      splits none (some (some (some b))) ps)))

/-- Joins are read from outside to inside. Their colours are lexical
depths, computed by the layout rather than supplied as data. -/
def joins {X : Type} (z : Nat) (E : List X) (a b : X) : List Pattern → Layout X
  | [] => tie a b
  | p :: ps =>
    checkAll (.fresh (z+1)) E ⊗ₗ hide (hide (hide (
      tag (some (some (some b))) (.box (some (some none))) ⊗ₗ
      tag (some none) (.atom (z+1)) ⊗ₗ
      place (.fresh (z+1)) 0 (some none) (some (some none)) none p ⊗ₗ
      joins (z+1) (E.map fun v => some (some (some v))) (some (some (some a))) none ps)))

def Colour.place {X : Type} (z : Nat) (E : List X) (a b : X) (c : Colour) :=
  hide (splits (some a) none c.down ⊗ₗ joins z (E.map some) none (some b) c.up)

variable {X : Type} {f : X → Ty} {a b : X} {E : List X}

theorem splitsRead (v : ∀ p ∈ ps, p.small n) (r : (splits a b ps).Real f)
    (h : Deriv n Γ t (f a)) : Deriv n Γ t (f b) := by
  induction ps generalizing X with
  | nil => rw [splits,realTie] at r; rwa [← r]
  | cons p ps i =>
    simp only [splits,realHide,realPair,realTag,realTest,add_some,add_none,Tag.read] at r
    obtain ⟨s,u,w,l,c,hp,hs⟩ := r
    rw [l] at h
    have ok := v p List.mem_cons_self
    obtain ⟨_,m,g⟩ := Pattern.read ok.1 hp
    obtain ⟨e,k⟩ := (m.read g).2 rfl
    change openAt u 0 s = w at e
    change s.level 0 = p.cost at k
    apply i (fun _ e => v _ (List.mem_cons_of_mem _ e)) hs
    change Deriv n Γ t w
    rw [← e]
    exact .inst h (k ▸ ok.2.2.1) c

theorem joinsRead (v : ∀ p ∈ ps, p.small n) (r : (joins z E a b ps).Real f)
    (h : Deriv n (E.map f) t (f a)) : Deriv n (E.map f) t (f b) := by
  induction ps generalizing X z with
  | nil => rw [joins,realTie] at r; rwa [← r]
  | cons p ps i =>
    simp only [joins,realPair,realAll,realHide,realTag,add_some,add_none,Tag.read] at r
    obtain ⟨fresh,s,u,w,l,k,hp,hs⟩ := r
    obtain ⟨_,m,g⟩ := Pattern.read (v _ List.mem_cons_self).1 hp
    have e : w.close (z+1) 0 = s := (m.read g).1 _ rfl k
    rw [l,← e]
    apply Deriv.gen fresh
    have q := i (fun _ e => v _ (List.mem_cons_of_mem _ e)) hs
    simp only [List.map_map,Function.comp_def,add_some,add_none] at q
    exact q h

theorem Colour.read {c : Colour} (v : c.fits n) (r : (c.place z E a b).Real f)
    (h : Deriv n (E.map f) t (f a)) : Deriv n (E.map f) t (f b) := by
  rw [place,realHide] at r
  obtain ⟨u,r⟩ := r
  rw [realPair] at r
  have i := splitsRead v.2.2 r.1 h
  have j := joinsRead v.1.2 r.2 (t := t)
  simp only [List.map_map,Function.comp_def,add_some,add_none] at j
  exact j i

end FrontierResearch
