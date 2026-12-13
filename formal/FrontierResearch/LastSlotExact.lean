import FrontierResearch.UsedExact

namespace FrontierResearch.LastSlot
open Term Ty Hide Switch Used

/-- Copy j+1 inputs, erasing k further inputs. Require at least
j+1+k+1 initial lambdas on the supplier and n ≤ k+2. -/
def Step (n j : Nat) (t u : Term) := Prefix.MoveWith 1 n j 0 t.shift u

theorem preserve (pos : 1 ≤ n) (s : Step n j t u) (h : Typable n t) : Typable n u :=
  Prefix.preserveWith 1 (Nat.le_refl _) pos s h

/-- The extra arrow is the type of the application that uses the
pending identity. It is still available after the transfer. -/
theorem transfer (le : n ≤ k+2) (j : Nat) (t : Term) :
    Step n (j+1) (program j k t) (target j k t) := by
  rw [Step,shift,(operands j k t).1.keepRen (by simp)]
  refine .root le ?_ ?_ (.fn (.fn (.here (Redirect.withTrail (Prefix.extra _ dummy) k))))
  · rw [supplier,arity,(gatherForm j k (d := 1) (z := .var 0) .var Nat.zero_lt_one).2.2]
    omega
  · have a := Prefix.Source.here (y := 1) (ρ := id) (Prefix.extra (j+1) (payload t))
    rw [renId] at a
    exact .arg a

theorem exactAt (pos : 2 ≤ n) (le : n ≤ k+2) (j : Nat) (t : Term) :
    Typable n (program j k t) ↔ Typable n t := by
  constructor
  · intro h
    obtain ⟨_,⟨_,s⟩,i⟩ := release j k t
    exact ((preserve (by omega) (transfer le j t) h).steps s).inside i
  · intro h
    have c : Clean (.scope 0) [] := by simp [Clean]
    have d := dummyType n
    exact share pos c (d.closed c).1 (supply _ _ (d.closed c).1 (d.closed c).2) d (payloadType pos h)

theorem zeroHoles (j : Nat) :
    Typable 2 (program j 0 (.var 4)) ∧
    ¬ Typable 2 (program j 0 (.app dup dup)) ∧
    Step 2 (j+1) (program j 0 (.app dup dup)) (target j 0 (.app dup dup)) := by
  have v : Scoped 5 (.var 4) := Nat.lt_succ_self 4
  rw [exactAt (by decide) (by decide),exactAt (by decide) (by decide)]
  exact ⟨monotone (by decide) (normalOne (normalAt .var v)),noLoop 2,transfer (by decide) _ _⟩

end FrontierResearch.LastSlot
