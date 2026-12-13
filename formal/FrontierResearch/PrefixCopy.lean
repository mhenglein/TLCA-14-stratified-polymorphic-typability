import FrontierResearch.LastSlotAgreement

namespace FrontierResearch.Prefix
open Ty Term Redirect

/-- The source is a prefix with j+1 inputs. Move it to the context
outside intervening lambdas before descending the other path. -/
inductive Source (j y : Nat) : Nat → (Nat → Nat) → Term → Term → Prop where
  | here : Call i j t → Source j y i ρ t (t.ren ρ)
  | fn : Source j y i ρ t v → Source j y i ρ (.app t u) v
  | arg : Source j y i ρ t v → Source j y i ρ (.app u t) v
  | body : Source j y (i+1) (drop y ρ) t v → Source j y i ρ (.lam t) v

def Offer (n j : Nat) (Γ : List Ty) (p : Ty) (v : Term) :=
  ∃ r, Results n p (j+1) r ∧ Deriv n Γ v r

theorem collect (s : Source j y i ρ t v) (w : Reduced n Γ t r q)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some p) (pos : 1 ≤ n)
    (z : Δ[y]? = some bottom)
    (map : ∀ i a, Γ[i]? = some a → Δ[ρ i]? = some a ∨ (1 ≤ n ∧ Δ[ρ i]? = some bottom)) :
    Offer n j Δ p v := by
  induction s generalizing Γ r q with
  | here a =>
    obtain ⟨_,_,_,_,d,_,_,_⟩ := w.decompose
    exact ⟨_,record a d e,d.reduced.forget.move c map⟩
  | fn _ ih =>
    obtain ⟨_,_,_,_,d,_,_,_⟩ := w.decompose
    cases d with | app f _ => exact ih f c e map
  | arg _ ih =>
    obtain ⟨_,_,_,_,d,_,_,_⟩ := w.decompose
    cases d with | app _ a => exact ih a c e map
  | body _ ih =>
    obtain ⟨_,_,_,_,d,_,_,_⟩ := w.decompose
    cases d with
    | lam b _ f =>
      refine ih f (by simp [Clean,b]; exact c) e ?_
      intro i a h
      cases i with
      | zero => exact .inr ⟨pos,z⟩
      | succ i => exact map i a h

/-- Fill the k places after the copied arguments. -/
def fill (y : Nat) (v : Term) : Nat → Term
  | 0 => v
  | k+1 => .app (fill y v k) (.var y)

/-- At each extra application reproduce the original openings of the
target. Only the discarded domains are allowed to differ. -/
theorem completeWith (spare : Nat) (small : spare ≤ 1) (s : Call i (j+k) t) (w : Core n Γ t r)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some p) (m : Trim n p)
    (a : Offer n j Γ p v) (z : Γ[y]? = some bottom) (pos : 1 ≤ n)
    (le : n ≤ d+k+1+spare) (l : j+1+(d+k)+spare ≤ p.rightLen) :
    ∃ r', Deriv n Γ (fill y v k) r' ∧ Trim n r' ∧ Aligned d r r' := by
  induction k generalizing t r d with
  | zero =>
    obtain ⟨_,o,b⟩ := a
    refine ⟨_,b,(o.keep (c _ (List.mem_of_getElem? e)) m).2,?_⟩
    have cases' : spare = 0 ∨ spare = 1 := by omega
    rcases cases' with rfl | rfl
    · exact agree (record s w e) o le l
    · exact LastSlot.agreeMore (record s w e) o le l
  | succ k ih =>
    cases s with
    | more call =>
      cases w with
      | app f _ =>
        obtain ⟨_,_,_,_,core,o,g,_⟩ := f.decompose
        cases g
        obtain ⟨_,u,m',h⟩ := ih call core (d := d+1) (by omega) (by omega)
        obtain ⟨_,q,b⟩ := mirror o h m'
        cases b with
        | arr gap =>
          obtain ⟨ca,ma⟩ := q.keep (u.closed c) m'
          exact ⟨_,.app (replay q u) (fromLeaf (.var z) pos ca.1),ma.2,gap⟩

theorem complete (s : Call i (j+k) t) (w : Core n Γ t r)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some p) (m : Trim n p)
    (a : Offer n j Γ p v) (z : Γ[y]? = some bottom) (pos : 1 ≤ n)
    (le : n ≤ d+k+1) (l : j+1+(d+k) ≤ p.rightLen) :
    ∃ r', Deriv n Γ (fill y v k) r' ∧ Trim n r' ∧ Aligned d r r' :=
  completeWith 0 (by decide) s w c e m a z pos le l

end FrontierResearch.Prefix
