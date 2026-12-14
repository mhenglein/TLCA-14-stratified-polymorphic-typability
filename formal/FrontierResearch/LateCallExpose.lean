import FrontierResearch.LateCallHead

namespace FrontierResearch.LateCall
open Span Span.Tree Reserve Shell Term Opaque Relay

theorem shifted (t : Tree m) (o) : t.term (o+1) = (t.term o).shift :=
  (move t o (o+1) Nat.succ fun _ => rfl).symm

/-- Replace a single occurrence of y. Reduction erases all of the
arguments along that path. No replacement is made inside them. -/
theorem expose {t : Tree m} (p : Head t j y d) (x : Fin m) (o : Nat) :
    ∃ u, SomeUses (y.val+o) ((pad d (.slot x)).term o) (t.term o) u ∧
      Run u ((pad j (.slot x)).term o) := by
  induction p generalizing o with
  | slot => exact ⟨_,.hit,.refl _⟩
  | later e ih =>
    obtain ⟨u,h,r⟩ := ih (o+1)
    rw [shifted (pad _ _)] at h
    rw [shifted] at r
    refine ⟨_,.under h,?_⟩
    rw [pad,delayTerm]
    exact r.lam
  | @join f j y d a e ih =>
    obtain ⟨u,h,r⟩ := ih o
    rw [pad,delayTerm] at r
    have g := Beta.root (b := ((pad j (.slot x)).term o).shift) (u := a.term o)
    rw [eraseArgument] at g
    exact ⟨_,.fn h,r.fn.trans (.one g)⟩

theorem site {ts : List (Tree m)} {t : Tree m} (p : At ts t) (n k : Nat) :
    LastInput.Seen n k ts t := by
  induction p with
  | entry e => exact LastInput.source e
  | fn _ ih => exact .see ih (.fn .here)
  | arg _ ih => exact .see ih (.arg .here)
  | @under t _ ih =>
    refine .see ih (.under ?_)
    rw [← shifted]
    exact .here

theorem gap {ts : List (Tree m)} {h : Fin m → Nat} (p : Pair ts y d x)
    (v : ∀ t, At ts t → t.Fits k h) : h y = h x + d := by
  obtain ⟨r,w,z⟩ := p
  have a : h r = h y + (k+1) := (v _ w).2.2 rfl
  have b : h r = (pad d (.slot x)).lengthAt k h + (k+1) := (v _ z).2.2 rfl
  rw [(LastInput.padEnough k d h x).2] at b
  omega

end FrontierResearch.LateCall
