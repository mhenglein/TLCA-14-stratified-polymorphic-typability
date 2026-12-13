import FrontierResearch.Alphabet
import FrontierResearch.Trees

namespace FrontierResearch

def bare : Term → Coloured
  | .var i => .var i ⟨[],[]⟩
  | .lam t => .lam (bare t) ⟨[],[]⟩
  | .app l r => .app (bare l) (bare r) ⟨[],[]⟩

theorem bareErase (t : Term) : (bare t).erase = t := by
  induction t <;> simp_all [bare,Coloured.erase]

theorem bareFits (t : Term) : (bare t).fits n := by
  induction t <;> simp_all [bare,Coloured.fits,Colour.fits,Fits]

theorem emptyList (h : Fits 0 ps) : ps = [] := by
  cases ps with
  | nil => rfl
  | cons a _ =>
    have e := h.2 a List.mem_cons_self
    exact (Nat.not_lt_of_ge e.2.2.1 e.2.1).elim

theorem emptyColour (h : Colour.fits 0 c) : c = ⟨[],[]⟩ := by
  cases c with
  | mk u d => exact congr (congrArg Colour.mk (emptyList h.1)) (emptyList h.2)

theorem onlyBare {p : Coloured} (h : p.fits 0) : p = bare p.erase := by
  induction p with
  | var i c => exact congrArg _ (emptyColour h)
  | lam p c i => exact congr (congrArg Coloured.lam (i h.2)) (emptyColour h.1)
  | app p q c i j =>
    exact congr (congr (congrArg Coloured.app (i h.2.1)) (j h.2.2)) (emptyColour h.1)

/-- With no marked paths the test is exactly simple typability. -/
theorem unmarked (t : Term) : clear (outline t (bare t)).graph ↔ Typable 0 t := by
  rw [noForbiddenWalks]
  refine ⟨fun h => ⟨_,bareErase _,bareFits _,h⟩,?_⟩
  rintro ⟨p,rfl,h,g⟩
  rwa [← onlyBare h]

theorem ordinaryRedex : clear (outline (.app ident ident) (bare (.app ident ident))).graph :=
  (unmarked _).mpr (redex 0)

theorem markedNecessary : ¬ clear (outline dup (bare dup)).graph :=
  fun h => noSimpleDup ((unmarked _).mp h)

theorem treeControl (f a : Calls) (k n : Nat) :
    let t := Term.app (Term.lam (f.join a).term) (first k)
    (∃ p ∈ paintings n t, clear (outline t p).graph) ↔ k + 2 ≤ n :=
  (finiteWalks _ _).symm.trans (Calls.exactOrder _ _ _ _)

end FrontierResearch
