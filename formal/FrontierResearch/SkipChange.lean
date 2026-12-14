import FrontierResearch.SpanExact

namespace FrontierResearch.Skip
open Span Term Ty

/-- Copy into one first argument, at any depth. Only the surrounding
slots can be free in a tree, so no intervening lambda captures a leaf. -/
inductive Change (i : Fin m) (a b : Tree m) : Tree m → Tree m → Prop where
  | here : Change i a b (.join (.slot i) a) (.join (.slot i) b)
  | fn : Change i a b f g → Change i a b (.join f x) (.join g x)
  | arg : Change i a b f g → Change i a b (.join x f) (.join x g)
  | under : Change i a b f g → Change i a b (.later f) (.later g)

/-- The same slot assumptions suffice when dropping unused binders. -/
theorem thin {t : Tree m} (d : Deriv n Γ (t.term p) b)
    (fr : ∀ x, Clean (.fresh x) Γ → Clean (.fresh x) Δ)
    (v : ∀ (i : Fin m) r, Γ[i.val+p]? = some r → Δ[i.val+o]? = some r) :
    Deriv n Δ (t.term o) b := by
  generalize e : t.term p = u at d
  induction d generalizing t p Δ o with
  | var w =>
    cases t with
    | slot i => cases e; exact .var (v i _ w)
    | _ => cases e
  | lam cl _ ih =>
    cases t with
    | later t =>
      cases e
      apply Deriv.lam cl
      apply ih _ _ rfl
      · intro x f
        obtain ⟨f₀,f₁⟩ := List.forall_mem_cons.mp f
        exact List.forall_mem_cons.mpr ⟨f₀,fr x f₁⟩
      · exact fun i r h => v i r h
    | _ => cases e
  | app _ _ l r =>
    cases t with
    | join f a => cases e; exact .app (l fr v rfl) (r fr v rfl)
    | _ => cases e
  | @gen x _ _ _ f _ ih => exact .gen (fr x f) (ih fr v e)
  | inst _ le cl ih => exact .inst (ih fr v e) le cl

theorem drop {t : Tree m} (d : Deriv n (a :: Γ) (t.term (o+1)) b) :
    Deriv n Γ (t.term o) b :=
  thin d (fun _ f => (List.forall_mem_cons.mp f).2) (fun _ _ h => h)

theorem lift {t : Tree m} (d : Deriv n Γ (t.term o) b) (c : Clean (.scope 0) Γ) :
    Deriv n (a :: Γ) (t.term (o+1)) b := by
  rw [← t.move o (o+1) Nat.succ (fun _ => rfl)]
  exact d.shift c

theorem Change.route {i : Fin m} {a b t u : Tree m} (s : Change i a b t u)
    (c : Clean (.scope 0) Γ) (d : Deriv n Γ (t.term o) r)
    (e : Γ[i.val+o]? = some x) (l : Locked n x) :
    Deriv n Γ (a.term o) x.input ∧ (Deriv n Γ (b.term o) x.input → Deriv n Γ (u.term o) r) := by
  generalize eq : t.term o = y at d
  induction d generalizing t u o with
  | var => cases s <;> cases eq
  | lam cl _ ih =>
    cases s with
    | under z =>
      cases eq
      obtain ⟨d,p⟩ := ih z (List.forall_mem_cons.mpr ⟨cl,c⟩) (o := o+1) e rfl
      exact ⟨drop d,fun w => .lam cl (p (lift w c))⟩
    | _ => cases eq
  | app f y a₁ a₂ =>
    cases s with
    | here =>
      cases eq
      have w := sameInput f c e l
      rw [← w]
      exact ⟨y,fun q => .app f q⟩
    | fn z =>
      cases eq
      obtain ⟨d,p⟩ := a₁ z c e rfl
      exact ⟨d,fun q => .app (p q) y⟩
    | arg z =>
      cases eq
      obtain ⟨d,p⟩ := a₂ z c e rfl
      exact ⟨d,fun q => .app f (p q)⟩
    | under => cases eq
  | gen fr _ ih =>
    obtain ⟨d,p⟩ := ih s c e eq
    exact ⟨d,fun q => .gen fr (p q)⟩
  | inst _ le cl ih =>
    obtain ⟨d,p⟩ := ih s c e eq
    exact ⟨d,fun q => .inst (p q) le cl⟩

end FrontierResearch.Skip
