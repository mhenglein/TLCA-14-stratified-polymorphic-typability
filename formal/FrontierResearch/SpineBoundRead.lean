import FrontierResearch.SpineBoundChoose

namespace FrontierResearch.SpineBound
open Span Span.Tree

/-- Count arguments directly on the raw term, starting at zero.
A delay consumes a waiting input. Always inspect its argument. -/
def short (n : Nat) : Tree m → Nat → Prop
  | .slot _, j => j < n
  | .later t, j => short n t (j-1)
  | .join f a, j => short n f (j+1) ∧ short n a 0

/-- Would argument j of this expression reach the first or the
nth or a later position at a variable? Positions begin at zero. -/
def needs (n : Nat) : Tree m → Nat → Prop
  | .slot _, j => j = 0 ∨ n ≤ j+1
  | .later _, 0 => False
  | .later t, j+1 => needs n t j
  | .join f _, j => needs n f (j+1)

/-- In a short call the only such input reaches position zero.
The ordinary projection evaluation therefore consumes it live. -/
theorem live {t : Tree m} (w : short n t p) (l : j < p) (v : needs n t j) (k) :
    (t.result k).2 = j := by
  induction t generalizing j p with
  | slot =>
    rw [short] at w
    rw [needs] at v
    simp only [result]
    omega
  | later t ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      rw [short] at w
      simp only [result,ih w (by omega : j < p-1) v]
  | join f a ih _ =>
    rw [short] at w
    simp only [result,ih w.1 (by omega : j+1 < p+1) v]

/-- A sufficient test using only the extra equations indicated by
needs. Keep all first-input equations, even beyond the bound. -/
def FitsMore (k n : Nat) (h : Fin m → Nat) : Tree m → Prop
  | .slot _ => True
  | .later t => FitsMore k n h t
  | .join f a => FitsMore k n h f ∧ FitsMore k n h a ∧
      ((f.result k).2 = 0 ∨ needs n f 0 →
        f.lengthAt k h = a.lengthAt k h + (k+1))

theorem enough {t : Tree m} {h : Fin m → Nat} (w : short n t p) (e : t.Fits k h) :
    FitsMore k n h t := by
  induction t generalizing p with
  | slot => trivial
  | later t ih => exact ih (p := p-1) w e
  | join f a ih ja =>
    rw [short] at w
    exact ⟨ih w.1 e.1,ja w.2 e.2.1,fun v =>
      e.2.2 (v.elim id (fun q => live w.1 (Nat.zero_lt_succ _) q k))⟩

theorem dropOne {f a : Tree m} {h : Fin m → Nat} (e : FitsMore k n h (.join f a)) :
    (join f a).lengthAt k h + 1 = f.lengthAt k h := by
  cases q : (f.result k).2 with
  | zero =>
    have eq := e.2.2 (.inl q)
    simp only [lengthAt,result,q] at *
    omega
  | succ j => simp [lengthAt,result,q,Nat.add_assoc]

end FrontierResearch.SpineBound
