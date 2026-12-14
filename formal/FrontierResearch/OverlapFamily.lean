import FrontierResearch.OverlapPool
import FrontierResearch.ReserveList

namespace FrontierResearch.Overlap
open Span Span.Tree Reserve Shell Term Relay Opaque

/-- The slots r, y, x, z are numbered 0, 1, 2, 3. -/
def chain : Nat → Tree 4 → Tree 4
  | 0,t => t
  | j+1,t => .join (chain j t) (.slot 2)

def entries (k : Nat) : List (Tree 4) :=
  [.join (.slot 0) (.slot 1), .join (.slot 0) (pad k (.slot 2)),
   chain k (.join (.slot 1) (.slot 3))]

def body (k : Nat) := Term.lam (collect (entries k))

def levels (k : Nat) (i : Fin 4) :=
  if i = 0 then 3*(k+1) else if i = 1 then 2*(k+1) else if i = 2 then k+2 else k+1

theorem skips (l : j ≤ k) :
    Good k (levels k) (chain j (.join (.slot 1) (.slot 3))) (k-j) := by
  induction j with
  | zero => exact .call .slot (by simp [levels,height]; omega)
  | succ j ih =>
    have g := ih (by omega)
    rw [show k-j = k-(j+1)+1 by omega] at g
    exact .skip g .slot

theorem survives (k) : Span.Quiet (Reveal.graphOf 4 k (body k)) := by
  apply Reserve.balanced (h := levels k) (ts := entries k)
  intro t ht
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ⟨_,.call .slot (by simp [height,levels]; omega)⟩
  · exact ⟨_,.call (padded .slot k) (by rw [padHeight]; simp [height,levels]; omega)⟩
  · exact ⟨_,skips (Nat.le_refl _)⟩

theorem listed {ts : List (Tree m)} {t : Tree m} (e : t ∈ ts) :
    Find (t.term 0) (.lam (collect ts)) := by
  apply Find.under
  rw [shift,move t 0 1 _ (fun _ => rfl)]
  induction ts with
  | nil => contradiction
  | cons a ts ih =>
    rcases List.mem_cons.mp e with rfl | y
    · exact .arg .here
    · exact .fn (ih y)

theorem atPad (k : Nat) (t : Tree m) :
    (pad k t).term 0 = hold k (t.term 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pad,delayTerm,ih,hold]

/-- Replace only the head y in y z x ... x. -/
theorem edit (j) (v : Term) :
    SomeUses 1 v ((chain j (.join (.slot 1) (.slot 3))).term 0)
      (Reveal.feed j (.app v (.var 3))) := by
  induction j with
  | zero => exact .fn .hit
  | succ j ih => exact .fn ih

end FrontierResearch.Overlap
