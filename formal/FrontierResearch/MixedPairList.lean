import FrontierResearch.TailCheckExamples

namespace FrontierResearch.MixedPair
open Term Ty Span Overlap Word Shell

/-- Number the slots r,x,z,y in that order. Parameters count
unused arguments after the first. -/
def row (c a b e : Nat) : Nat → Nat
  | 0 => c
  | 1 => a
  | 2 => b
  | _ => e

def call (i j : Fin 4) := Tree.join (.slot i) (.slot j)
def pair := [call 0 1,call 0 2]
def triple := call 1 3 :: pair

def listTerm (r : Nat → Nat) (ts : List (Tree m)) :=
  Overlap.block m (fun i => first (r i)) (.lam (collect ts))

theorem assemble {ts : List (Tree m)} {a : Nat → Ty} (pos : 1 ≤ n)
    (p : ∀ i, i < m → Deriv n [] (first (r i)) (a i))
    (u : ∀ Γ : List Ty, (∀ i, i < m → Γ[i+1]? = some (a i)) →
      ∀ t ∈ ts, ∃ b, Deriv n Γ (t.term 1) b) :
    Typable n (listTerm r ts) := by
  have cl i l := (p i l).closed (by simp [Clean])
  have c : Clean (.scope 0) (bottom :: env m a []) := by
    intro b hb
    simp [env] at hb
    rcases hb with rfl | ⟨i,l,rfl⟩
    · exact Nat.zero_lt_one
    · exact cl i l
  have d := atObserver pos c rfl (u _ (fun _ l => lookup l))
  have v : Deriv n (env m a []) (.lam (collect ts)) (.arr bottom bottom) :=
    .lam Nat.zero_lt_one d
  exact ⟨[],_,by simp [Clean],Word.supply (abstractAll cl v) p⟩

theorem read {ts : List (Tree m)} {r : Nat → Nat} (x : Inputs n m (fun i => first (r i)) Γ a)
    (w : Reduced n (env m a Γ) (.lam (collect ts)) z p)
    (e : Tree.join (.slot i) (.slot j) ∈ ts) (l : n ≤ r i.val+1) :
    ∃ q, Reduced n (env m a Γ) (.var j.val) (a i.val).input q := by
  obtain ⟨_,_,d⟩ := common (.see .start (listed e)) x w
  exact shared .here d x.allClean (lookup i.isLt) (x.lock i.isLt ⟨_,0,l,.nil⟩)

end FrontierResearch.MixedPair
