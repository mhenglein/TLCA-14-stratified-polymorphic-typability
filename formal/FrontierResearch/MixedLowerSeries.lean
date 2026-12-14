import FrontierResearch.MixedLockControl

namespace FrontierResearch.MixedLower
open Term Ty Span Shell MixedLock

/-- The arity of mark k is k+1. Only marked positions need a test for length. -/
structure Series where
  height : Nat
  hit : Nat → Nat → Prop
  long : Nat → Prop

def Series.drop (a : Series) (j : Nat) : Series :=
  ⟨a.height - j, fun i => a.hit (j+i), fun i => a.long (j+i)⟩

structure Valid (n : Nat) (a : Series) : Prop where
  room : ∀ d k, a.hit d k → n ≤ k+1 ∧ d+(k+1) ≤ a.height
  same : ∀ d k j, a.hit d k → a.hit d j → a.long d → k = j

structure Link (n : Nat) (a b : Series) : Prop where
  eq : a.height = b.height
  send : ∀ d k, a.hit d k → b.hit d k
  back : ∀ d k, n ≤ d+1 → b.hit d k → a.hit d k
  keep : ∀ d k, a.hit d k → (a.long d ↔ b.long d)

theorem Link.refl (n) (a : Series) : Link n a a :=
  ⟨rfl,fun _ _ => id,fun _ _ _ => id,fun _ _ _ => Iff.rfl⟩

theorem Link.trans (u : Link n a b) (v : Link n b c) : Link n a c :=
  ⟨u.eq.trans v.eq,fun i j h => v.send _ _ (u.send i j h),
    fun i j l h => u.back i j l (v.back i j l h),
    fun i j h => (u.keep i j h).trans (v.keep _ _ (u.send _ _ h))⟩

theorem Link.drop (u : Link n a b) (j : Nat) : Link n (a.drop j) (b.drop j) :=
  ⟨congrArg (· - j) u.eq,fun i => u.send (j+i),fun i k l => u.back (j+i) k (by omega),
    fun i => u.keep (j+i)⟩

theorem Series.twice (a : Series) (j l) : (a.drop j).drop l = a.drop (j+l) := by
  simp [Series.drop,Nat.add_assoc,Nat.sub_sub]

theorem Series.zero (a : Series) : a.drop 0 = a := by
  simp [Series.drop]

/-- Require a long input for each projection at a called position. -/
def Call (n : Nat) (f a : Series) :=
  ∀ k, f.hit 0 k → f.long 0 ∧ Link n a (f.drop (k+1))

inductive Read (n : Nat) (a : Fin m → Series) : Tree m → Series → Prop where
  | slot : Valid n b → Link n (a i) b → Read n a (.slot i) b
  | later : Valid n b → Read n a t u → Link n u (b.drop 1) → Read n a (.later t) b
  | join : Valid n b → Read n a f u → Read n a t v → Link n (u.drop 1) b →
      Call n u v → Read n a (.join f t) b

theorem Read.change (v : Read n a t u) (l : Link n u w) (p : Valid n w) : Read n a t w := by
  cases v with
  | slot _ q => exact .slot p (q.trans l)
  | later _ d q => exact .later p d (q.trans (l.drop 1))
  | join _ f t q h => exact .join p f t (q.trans l) h

def Possible (n : Nat) (r : Nat → Nat) (ts : List (Tree m)) :=
  ∃ a : Fin m → Series, (∀ i, Valid n (a i) ∧ (a i).hit 0 (r i.val)) ∧
    ∀ t ∈ ts, ∃ b, Read n a t b

end FrontierResearch.MixedLower
