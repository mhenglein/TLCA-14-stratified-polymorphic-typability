import FrontierResearch.SkipWalk

namespace FrontierResearch.Skip
open Span Span.Tree Term

/-- Slots 0,1,2,3,4 stand for r,y,x,p,z respectively. -/
def trail : Nat → Tree 5 → Tree 5
  | 0,t => t
  | j+1,t => .join (trail j t) (.slot 2)

def offer : Tree 5 := .join (.slot 0) (.slot 1)

def ask (k : Nat) (u : Tree 5) (v : Fin 5) : Tree 5 :=
  .join (trail k (.join (.slot 0) u)) (.slot v)

def pair (k : Nat) (u : Tree 5) (v : Fin 5) : List (Tree 5) := [offer,ask k u v]

theorem through (u : Tree 5) (j : Nat) :
    Change 0 u (.slot 1) (trail j (.join (.slot 0) u)) (trail j offer) := by
  induction j with
  | zero => exact .here
  | succ _ ih => exact .fn ih

theorem pending {t : Tree 5} {i : Fin 5} (e : t.result k = (i,r)) (z : j ≤ r) :
    (trail j t).result k = (i,r-j) := by
  induction j with
  | zero => simpa [trail]
  | succ j ih =>
    rw [trail,result,ih (by omega)]
    have x : r-j = r-(j+1)+1 := by omega
    simp only [x]

theorem returns (k : Nat) : (trail k offer).result k = (1,0) := by
  have e : offer.result k = (1,k) := rfl
  simpa using pending e (Nat.le_refl k)

theorem combine {u : Tree 5} (d : Obtained body offer) (t : Obtained body (ask k u 1)) :
    expanded 5 k body 1 1 (k+1) := by
  have e := returns k
  have p : Link k (ask k (.slot 1) 1) 1 1 (k+1) := by
    have w := Link.call (k := k) (f := trail k offer) (a := .slot 1)
      (by rw [e])
    rw [e] at w
    simp only [result,Nat.zero_add] at w
    exact w
  exact ⟨_,.copy d t .here (.fn (through u k)),p⟩

theorem loop (k : Nat) (u : Tree 5) :
    expanded 5 k (.lam (collect (pair k u 1))) 1 1 (k+1) := by
  have d : Obtained (.lam (collect (pair k u 1))) offer := listed List.mem_cons_self
  have t : Obtained (.lam (collect (pair k u 1))) (ask k u 1) :=
    listed (by simp [pair])
  exact combine d t

/-- The step revealing the donor erases the recipient. -/
def mixed (k : Nat) (u : Tree 5) : Term :=
  .app (.app (.lam (.var 1)) ((ask k u 1).term 0)) (.var 1)

theorem across (l : n ≤ k+1) (u : Tree 5) : ¬ Typable n (block 5 k (mixed k u)) := by
  have s : Steps 1 (mixed k u) (offer.term 0) := .cons (.fn .root) .nil
  have d : Obtained (mixed k u) offer := .see s (.here rfl)
  have t : Obtained (mixed k u) (ask k u 1) := .see .nil (.fn (.arg (.here rfl)))
  intro ok
  have q := quiet l ok _ _ (.edge (combine d t))
  omega

/-- The donor forces failure independently of the second argument. -/
theorem threshold (pos : 2 ≤ n) (k : Nat) (u : Tree 5) :
    Typable n (program k (pair k u 1)) ↔ k+2 ≤ n := by
  constructor
  · intro d
    by_cases h : n ≤ k+1
    · have q := quiet h (u := .lam (collect (pair k u 1))) d _ _ (.edge (loop k u))
      omega
    · omega
  · exact fun h => upper pos (.inl h)

end FrontierResearch.Skip
