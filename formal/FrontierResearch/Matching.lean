import FrontierResearch.Support
import FrontierResearch.Saturate

namespace FrontierResearch
deriving instance DecidableEq for Guard
deriving instance DecidableEq for Tag
deriving instance DecidableEq for Fact

namespace Check
open Fact
variable {V : Type}

/-- An explicit finite carrier. Instances used below list just printed sites. -/
structure Domain (V : Type) where
  items : List V
  mem : ∀ v, v ∈ items

def pairs (d : Domain V) := cross d.items d.items Prod.mk

theorem pairMem (d : Domain V) (x y : V) : (x,y) ∈ pairs d :=
  inCross.mpr ⟨x,d.mem _,y,d.mem _,rfl⟩

/-- All conditional implications "parents equal implies children equal". -/
def descent : Fact V → Fact V → List ((V × V) × (V × V))
  | .tag v (.fork a b), .tag w (.fork c d) => [((v,w), (a,c)), ((v,w), (b,d))]
  | .tag v (.box a), .tag w (.box b) => [((v,w), (a,b))]
  | _, _ => []

def links (G : Graph V) := G.flatMap fun l => G.flatMap fun r => descent l r

theorem descended {G : Graph V} (h : (p,q) ∈ links G) (e : Forced G p.1 p.2) :
    Forced G q.1 q.2 := by
  obtain ⟨l,a,b⟩ := List.mem_flatMap.mp h
  obtain ⟨r,c,m⟩ := List.mem_flatMap.mp b
  unfold descent at m
  split at m
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .left e a c
    · exact .right e a c
  · simp only [List.mem_singleton,Prod.mk.injEq] at m
    rcases m with ⟨rfl,rfl⟩
    exact .child e a c
  · contradiction

theorem linked {G : Graph V} (a : l ∈ G) (b : r ∈ G) (m : z ∈ descent l r) :
    z ∈ links G :=
  List.mem_flatMap.mpr ⟨_,a,List.mem_flatMap.mpr ⟨_,b,m⟩⟩

abbrev inferPair (steps : List ((V × V) × (V × V))) (s : List (V × V)) (p : V × V) :=
  p.1 = p.2 ∨ (p.2,p.1) ∈ s ∨
  (∃ t ∈ s, t.1 = p.1 ∧ (t.2,p.2) ∈ s) ∨
  ∃ t ∈ steps, t.2 = p ∧ t.1 ∈ s

variable [DecidableEq V]

def matching (d : Domain V) (G : Graph V) :=
  let L := links G
  saturate (pairs d) (fun p => Forced G p.1 p.2) (inferPair L) (by
    intro s h p r
    rcases r with e | e | ⟨q,a,b,c⟩ | ⟨⟨x,y⟩,a,b,c⟩
    · rw [e]; exact .refl
    · exact (h _ e).symm
    · rw [← b]; exact (h _ a).trans (h _ c)
    · change y = p at b
      subst p
      exact descended a (h _ c))

theorem matchIff (d : Domain V) (G : Graph V) : (x,y) ∈ (matching d G).rows ↔ Forced G x y := by
  let m := matching d G
  refine ⟨m.sound _,?_⟩
  intro p
  induction p with
  | refl => exact m.closed _ (pairMem d _ _) (.inl rfl)
  | symm _ h => exact m.closed _ (pairMem d _ _) (.inr (.inl h))
  | trans _ _ h k => exact m.closed _ (pairMem d _ _) (.inr (.inr (.inl ⟨_,h,rfl,k⟩)))
  | left _ l r h =>
    apply m.closed _ (pairMem d _ _)
    right; right; right
    exact ⟨_,linked l r List.mem_cons_self,rfl,h⟩
  | right _ l r h =>
    apply m.closed _ (pairMem d _ _)
    right; right; right
    exact ⟨_,linked l r (List.mem_cons_of_mem _ List.mem_cons_self),rfl,h⟩
  | child _ l r h =>
    apply m.closed _ (pairMem d _ _)
    right; right; right
    exact ⟨_,linked l r List.mem_cons_self,rfl,h⟩

end Check
end FrontierResearch
