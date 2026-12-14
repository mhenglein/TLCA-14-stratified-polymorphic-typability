import FrontierResearch.UniversalSmall

namespace FrontierResearch.Universal
open Ty Term ManyCalls Difference Hide Switch

/-- Read r P₃ P₂ in function position. All choices of W at the
type of r can expose the very same three assumptions. -/
theorem expose (c : Clean (.scope 0) Γ) (ct : Closed t)
    (d : Reduced n (t :: Γ) (call (.var 0) (first 1)) (.arr a b) j) :
    ∃ p q, Deriv n (t :: Γ) (first 2) p ∧ Deriv n (t :: Γ) (first 1) q ∧
      ∀ {h v z}, Reduced n Γ (low h v) t z →
        Deriv n (a :: q :: p :: Γ) (active h v).shift b := by
  obtain ⟨_,_,_,_,outer,r,cl,_⟩ := d.decompose
  cases cl
  cases outer with
  | app left q =>
    obtain ⟨_,_,_,_,inner,o,cl,_⟩ := left.decompose
    cases cl
    cases inner with
    | app head p =>
      obtain ⟨_,l⟩ := Redirect.lookupArrow head rfl
      refine ⟨_,_,p.forget,q.forget,?_⟩
      intro h v z w
      have clean := List.forall_mem_cons.mpr ⟨ct,c⟩
      have c₁ := List.forall_mem_cons.mpr ⟨p.forget.closed clean,c⟩
      have c₂ := List.forall_mem_cons.mpr ⟨q.forget.closed clean,c₁⟩
      obtain ⟨_,x⟩ := Tail.openAll l c w
      obtain ⟨_,y⟩ := Relay.bodyAt x
      obtain ⟨_,u⟩ := Tail.openAll o c₁ y
      obtain ⟨_,v⟩ := Relay.bodyAt u
      obtain ⟨_,e⟩ := Tail.openAll r c₂ v
      obtain ⟨_,f⟩ := Relay.bodyAt e
      exact f.forget

/-- Discharge the first three assumptions simultaneously. The first
slot is unused, but its assumption still needs a legal replacement. -/
def fill : Nat → Term
  | 0 => .var 0
  | 1 => first 1
  | 2 => first 2
  | i+3 => .var i

theorem plug (pos : 1 ≤ n) (c : Clean (.scope 0) Γ) (ct : Closed t)
    (ca : Closed a) (u : Deriv n (t :: Γ) (first 2) p)
    (w : Deriv n (t :: Γ) (first 1) q)
    (x : Deriv n (a :: q :: p :: Γ) s r) :
    Deriv n (leavesEnv (Γ.length+1)) (s.subst fill) r := by
  have clean := List.forall_mem_cons.mpr ⟨ct,c⟩
  have z := x.fill (τ := fill) (leavesClean (Γ.length+1)) (properAtom (n := n)) (by
    intro i b h
    rw [subId]
    match i with
    | 0 =>
      have eq : a = b := Option.some.inj h
      subst b
      exact fromLeaf (.var (by simp [leavesEnv])) pos ca
    | 1 =>
      have eq : q = b := Option.some.inj h
      subst b
      exact w.free clean pos (Nat.le_refl _)
    | 2 =>
      have eq : p = b := Option.some.inj h
      subst b
      exact u.free clean pos (Nat.le_refl _)
    | i+3 =>
      change Γ[i]? = some b at h
      have lt := (List.getElem?_eq_some_iff.mp h).choose
      have bcl := c b (List.mem_of_getElem? h)
      exact fromLeaf (.var (by simp [leavesEnv,Nat.lt_succ_of_lt lt])) pos bcl)
  rwa [subId] at z

end FrontierResearch.Universal
