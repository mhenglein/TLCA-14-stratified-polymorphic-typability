import FrontierResearch.PairChecks
import FrontierResearch.MonadicLimit

namespace FrontierResearch.Cut

abbrev Choice (h d : Nat) := Fin d → Fin h

/-- The active participant can accept locally or pass control to its
peer with a message. Its state remains private until its next turn.
There need be no transition and choices need not be deterministic. -/
structure Party (X S M : Type) where
  start : X → S
  accept : X → S → Option M → Prop
  send : X → S → Option M → M → S → Prop

variable {X S M : Type}

/-- Only crossing messages are recorded. The active party changes
at every crossing. The last party can accept without returning. -/
inductive Run : Party X S M → Party X S M → X → X → S → S → Option M → List M → Prop where
  | stop {p q : Party X S M} : p.accept x s i → Run p q x y s t i []
  | pass {p q : Party X S M} : p.send x s i m u → Run q p y x t u (some m) ms →
      Run p q x y s t i (m :: ms)

/-- Mix private histories, even if each party made its own hidden
choices. The transcript pins down every shared observation. -/
theorem splice (a : Run p q x y s t i ms) (b : Run p q z w u v i ms) :
    Run p q x w s v i ms ∧ Run p q z y u t i ms := by
  induction a generalizing z w u v with
  | stop f =>
    cases b with
    | stop g => exact ⟨.stop f,.stop g⟩
  | pass f _ ih =>
    cases b with
    | pass g h =>
      obtain ⟨l,r⟩ := ih h
      exact ⟨.pass f r,.pass g l⟩

def Trace (p q : Party X S M) (x y : X) (ms : List M) :=
  Run p q x y (p.start x) (q.start y) none ms

def Decides (n r k : Nat) (p q : Party (Choice h d) S M) :=
  ∀ a b, (∃ ms, Trace p q a b ms) ↔ Typable n (Pair.program r k a b)

variable {lft rgt : Party (Choice h d) S M}

theorem separate (n1 : 1 ≤ n) (le : n ≤ k+1) (ok : Decides n r k lft rgt)
    (f : Trace lft rgt a a ms) (g : Trace lft rgt b b ms) : a = b :=
  ((Pair.padded n1 r k a b).mp ((ok a b).mp ⟨ms,(splice f g).1⟩)).resolve_left (by omega)

theorem witness (n1 : 1 ≤ n) (ok : Decides n r k lft rgt) (a : Choice h d) :
    ∃ ms, Trace lft rgt a a ms :=
  (ok _ _).mpr ((Pair.padded n1 r k a a).mpr (.inr rfl))

/-- A lower bound for any available set of accepting conversations,
or for a finite list of distinct local summaries. -/
theorem count {A : Type} (f : Choice h d → A)
    (inj : ∀ x y, f x = f y → x = y)
    (xs : List A) (mem : ∀ x, f x ∈ xs) : h^d ≤ xs.length := by
  obtain ⟨a,unique⟩ := Word.digits h d
  have nodup : ((List.finRange (h^d)).map (f ∘ a)).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange (h^d)).imp (fun ne e =>
      ne (unique _ _ (inj _ _ e))))
  have sub : (List.finRange (h^d)).map (f ∘ a) ⊆ xs := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact mem _
  simpa using nodup.length_le_of_subset sub

theorem distinct (n1 : 1 ≤ n) (le : n ≤ k+1) (ok : Decides n r k lft rgt)
    (xs : List (List M)) (covers : ∀ a, ∃ t ∈ xs, Trace lft rgt a a t) :
    h^d ≤ xs.length := by
  let f (x) := Classical.choose (covers x)
  have mem x : f x ∈ xs := (Classical.choose_spec (covers x)).1
  have run x : Trace lft rgt x x (f x) := (Classical.choose_spec (covers x)).2
  apply count f _ xs mem
  intro x y e
  exact separate n1 le ok (e ▸ run x : Trace lft rgt x x (f y)) (run y)

end FrontierResearch.Cut
