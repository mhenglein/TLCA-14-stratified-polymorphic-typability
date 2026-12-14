import FrontierResearch.OverlapTransfer
import FrontierResearch.OpaquePartial

namespace FrontierResearch.Overlap
open Term Ty Shell Opaque

/-- The replacement may itself mention i. Do not recurse into it. -/
theorem replace (s : SomeUses i v t u) (h : Deriv n Γ t b)
    (e : Γ[i]? = some a) (d : Deriv n Γ v a) (c : Clean (.scope 0) Γ) :
    Deriv n Γ u b := by
  induction h generalizing i v u a with
  | var r =>
    cases s
    rw [e] at r
    cases r
    exact d
  | lam f _ ih =>
    cases s with
    | under p =>
      exact .lam f (ih p e (d.shift c) (List.forall_mem_cons.mpr ⟨f,c⟩))
  | app x y l r =>
    cases s with
    | fn p => exact .app (l p e d c) y
    | arg p => exact .app x (r p e d c)
    | both p q => exact .app (l p e d c) (r q e d c)
  | gen f _ ih => exact .gen f (ih s e d c)
  | inst _ l z ih => exact .inst (ih s e d c) l z

theorem redirect (le : n ≤ d+1) (l : d+1 ≤ a.rightLen) (c : Clean (.scope 0) Γ)
    (e : Γ[i]? = some a) (v : Deriv n Γ (.var i) b) (w : Deriv n Γ (hold d t) b)
    (h : Deriv n Γ f z) (s : SomeUses i (hold d t) f f') :
    Deriv n (pruneEnv n Γ) f' (prune n some z) := by
  obtain ⟨_,p⟩ := normalize h c
  exact replace s p.forget (by simp [pruneEnv,e]) (pruned le l c e v w) (pruneClean c)

/-- An occurrence that is independent of intervening binders. -/
inductive Find : Term → Term → Prop where
  | here : Find t t
  | fn : Find t f → Find t (.app f u)
  | arg : Find t u → Find t (.app f u)
  | under : Find t.shift b → Find t (.lam b)

theorem seen (f : Find t b) (w : Reduced n Γ b a q) :
    ∃ z p, Reduced n Γ t z p := by
  induction w generalizing t with
  | var e => cases f; exact ⟨_,_,.var e⟩
  | app l r u v =>
    cases f with
    | here => exact ⟨_,_,.app l r⟩
    | fn p => exact u p
    | arg p => exact v p
  | lam c h w ih =>
    cases f with
    | here => exact ⟨_,_,.lam c h w⟩
    | under p =>
      obtain ⟨_,_,r⟩ := ih p
      exact ⟨_,_,remove r⟩
  | gen _ _ _ ih | inst _ _ _ _ ih => exact ih f

theorem shared (f : Find (.app (.var r) t) b) (w : Reduced n Γ b a q)
    (c : Clean (.scope 0) Γ) (e : Γ[r]? = some p) (l : Locked n p) :
    ∃ j, Reduced n Γ t p.input j := by
  obtain ⟨_,_,z⟩ := seen f w
  obtain ⟨_,_,_,_,v,_⟩ := z.decompose
  cases v with
  | app x y =>
    have h := sameInput x.forget c e l
    rw [← h]
    exact ⟨_,y⟩

end FrontierResearch.Overlap
