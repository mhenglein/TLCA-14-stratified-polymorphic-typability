import FrontierResearch.SpineBoundExact
import FrontierResearch.LastInputMiddle

namespace FrontierResearch.LateCall
open Span Span.Tree Reserve SpineBound

/-- Follow the head, carrying j waiting arguments and ignoring
the actual suppliers. Record the slot and how many inputs precede
the next one there. A lambda with no waiting input stops the path. -/
inductive Head : Tree m → Nat → Fin m → Nat → Prop where
  | slot : Head (.slot y) d y d
  | later : Head t j y d → Head (.later t) (j+1) y d
  | join : Head f (j+1) y d → Head (.join f a) j y d

theorem locate {t : Tree m} (v : needs n t j) (e : (t.result k).2 ≠ j) :
    ∃ y d, Head t j y d ∧ n ≤ d+1 := by
  induction t generalizing j with
  | slot y =>
    rw [needs] at v
    simp only [result] at e
    exact ⟨y,j,.slot,by omega⟩
  | later t ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      obtain ⟨y,d,p,l⟩ := ih v (by intro q; simp [result,q] at e)
      exact ⟨y,d,.later p,l⟩
  | join f a ih _ =>
    obtain ⟨y,d,p,l⟩ := ih (j := j+1) v (by intro q; simp [result,q] at e)
    exact ⟨y,d,.join p,l⟩

theorem count {h : Fin m → Nat} {t : Tree m} (p : Head t j y d) (v : t.Fits k h) :
    t.lengthAt k h + d = h y + j := by
  induction p with
  | slot => simp [lengthAt,result]
  | later _ ih =>
    have w := ih v
    simp only [lengthAt,result] at *
    omega
  | @join f _ _ _ a _ ih =>
    have u := ih v.1
    have z : (join f a).lengthAt k h + 1 = f.lengthAt k h := by
      cases q : (f.result k).2 with
      | zero =>
        have r := v.2.2 q
        simp only [lengthAt,result,q] at *
        omega
      | succ j => simp [lengthAt,result,q,Nat.add_assoc]
    omega

/-- All the original subterms, including erased arguments. -/
inductive At (ts : List (Tree m)) : Tree m → Prop where
  | entry : t ∈ ts → At ts t
  | fn : At ts (.join f a) → At ts f
  | arg : At ts (.join f a) → At ts a
  | under : At ts (.later t) → At ts t

def Pair (ts : List (Tree m)) (y : Fin m) (d : Nat) (x : Fin m) :=
  ∃ r, At ts (.join (.slot r) (.slot y)) ∧ At ts (.join (.slot r) (pad d (.slot x)))

/-- Add all calls obtained this way. Only original subterms
are used as premises. -/
inductive Added (n : Nat) (ts : List (Tree m)) : Tree m → Prop where
  | old : t ∈ ts → Added n ts t
  | send : At ts (.join f a) → Head f 0 y d → n ≤ d+1 → Pair ts y d x →
      Added n ts (.join (.slot x) a)

def edges (n k : Nat) (ts : List (Tree m)) : Graph m :=
  fun i j d => ∃ t, Added n ts t ∧ t.Link k i j d

def Covered (n k : Nat) (ts : List (Tree m)) :=
  ∀ f a y d, At ts (.join f a) → Head f 0 y d → n ≤ d+1 →
    (f.result k).2 ≠ 0 → ∃ x, Pair ts y d x

end FrontierResearch.LateCall
