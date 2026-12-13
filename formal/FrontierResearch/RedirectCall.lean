import FrontierResearch.RedirectSpine

namespace FrontierResearch.Redirect
open Ty Term

/-- A first argument for this precise binding, before any quantifier
rules at the result of the application. -/
def Input (n : Nat) (Γ : List Ty) (p : Ty) (v : Term) :=
  ∃ a r j, Opens n p (.arr a r) j ∧ Deriv n Γ v a

theorem lookupArrow (w : Reduced n Γ (.var i) (.arr a r) q)
    (e : Γ[i]? = some p) : ∃ j, Opens n p (.arr a r) j := by
  obtain ⟨_,_,j,_,core,o,g,_⟩ := w.decompose
  cases core with
  | var v =>
    cases g
    rw [e] at v
    cases v
    exact ⟨j,o⟩

/-- An application of i to one argument and j more. -/
inductive Call (i : Nat) : Nat → Term → Prop where
  | one : Call i 0 (.app (.var i) v)
  | more : Call i j t → Call i (j+1) (.app t u)

def feed (i y : Nat) (v : Term) : Nat → Term
  | 0 => .app (.var i) v
  | j+1 => .app (feed i y v j) (.var y)

/-- Induction on the number of arguments supplied. Between uses of
the application rule only openings can precede an arrow. -/
theorem carry (s : Call i j t) (w : Core n Γ t r)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some p) (m : Trim n p)
    (a : Input n Γ p v) (z : Γ[y]? = some bottom) (pos : 1 ≤ n)
    (le : n ≤ k+1) (l : k+1 ≤ p.rightLen) (count : d+j = k) :
    ∃ r', Deriv n Γ (feed i y v j) r' ∧ Trim n r' ∧ Aligned d r r' := by
  induction s generalizing r d with
  | one =>
    cases w with
    | app f _ =>
      obtain ⟨_,o⟩ := lookupArrow f e
      obtain ⟨_,_,_,q,h⟩ := a
      have t := (q.keep (c _ (List.mem_of_getElem? e)) m).2
      have eq : d = k := count
      subst d
      exact ⟨_,.app (replay q (.var e)) h,t.2,results o q le l⟩
  | more _ ih =>
    cases w with
    | app f _ =>
      obtain ⟨_,_,_,_,core,o,g,_⟩ := f.decompose
      cases g
      obtain ⟨_,u,m',h⟩ := ih core (d := d+1) (by omega)
      obtain ⟨_,q,b⟩ := mirror o h m'
      cases b with
      | arr gap =>
        obtain ⟨ca,ma⟩ := q.keep (u.closed c) m'
        exact ⟨_,.app (replay q u) (fromLeaf (.var z) pos ca.1),ma.2,gap⟩

theorem replaceCall (s : Call i k t) (w : Reduced n Γ t r q)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some p) (m : Trim n p)
    (a : Input n Γ p v) (z : Γ[y]? = some bottom) (pos : 1 ≤ n)
    (le : n ≤ k+1) (l : k+1 ≤ p.rightLen) :
    Deriv n Γ (feed i y v k) r := by
  obtain ⟨_,_,_,_,core,o,g,_⟩ := w.decompose
  obtain ⟨_,u,_,h⟩ := carry s core c e m a z pos le l (Nat.zero_add k)
  cases h
  exact finish g (replay o u)

end FrontierResearch.Redirect
