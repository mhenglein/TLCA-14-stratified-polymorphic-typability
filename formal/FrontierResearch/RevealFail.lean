import FrontierResearch.RevealPass

namespace FrontierResearch.Reveal
open Span Span.Tree Skip Term Relay Shell

def feed : Nat → Term → Term
  | 0,t => t
  | j+1,t => .app (feed j t) (.var 2)

theorem populate (j) :
    Plug k 0 (Skip.trail j (.join (.slot 3) (.slot 0)))
      (feed j (.app (first k) (.var 0))) := by
  induction j with
  | zero => exact .fn .put .keep
  | succ _ ih => exact .fn ih .keep

theorem peel (l : j ≤ k) :
    Run (feed j (.app (first k) (.var 0))) (hold (k-j) (.var 0)) := by
  induction j with
  | zero =>
    have b := Beta.root (b := delay 0 k) (u := .var 0)
    rw [held] at b
    exact .one b
  | succ j ih =>
    have r := ih (by omega)
    rw [show k-j = k-(j+1)+1 by omega,hold] at r
    have b := Beta.root (b := (hold (k-(j+1)) (.var 0)).shift) (u := .var 2)
    rw [eraseArgument] at b
    exact r.fn.trans (.one b)

theorem seen (k : Nat) : Closure k (body k) offer := by
  have v : Closure k (body k) (hidden k) := .start (listed (ts := tests k) List.mem_cons_self)
  have w : Run (.app (feed k (.app (first k) (.var 0))) (.var 1)) (offer.term 0) := by
    have s := peel (Nat.le_refl k)
    rw [Nat.sub_self] at s
    exact s.fn
  obtain ⟨_,r⟩ := w
  exact .reveal v (.fn (populate k) .keep) r (.here rfl)

theorem weight (k : Nat) : graphOf 5 k (body k) 1 1 (k+1) := by
  have t : Closure k (body k) (ask k waiting 1) :=
    .start (listed (ts := tests k) (by simp [tests]))
  have w := Link.call (k := k) (f := Skip.trail k offer) (a := .slot 1)
    (by rw [returns])
  rw [returns] at w
  simp only [result,Nat.zero_add] at w
  exact ⟨_,.copy (seen k) t .here (.fn (through waiting k)),w⟩

/-- No number of copies on visible calls detects the obstruction.
One selective use of a supplied projection suffices. -/
theorem separation (k : Nat) (pos : 2 ≤ n) :
    Span.Quiet (expanded 5 k (body k)) ∧ ¬ Span.Quiet (graphOf 5 k (body k)) ∧
    (Typable n (program k (tests k)) ↔ k+2 ≤ n) := by
  have z : ¬ Span.Quiet (graphOf 5 k (body k)) := by
    intro q
    have := q _ _ (.edge (weight k))
    omega
  refine ⟨survives k,z,?_,fun e => upper pos (.inl e)⟩
  intro d
  by_cases l : n ≤ k+1
  · exact (z (quiet l d)).elim
  · omega

end FrontierResearch.Reveal
