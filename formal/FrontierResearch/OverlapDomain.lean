import FrontierResearch.RevealFail
import FrontierResearch.FixedPrefix

namespace FrontierResearch.Overlap
open Term Ty Shell Redirect

/-- Pull a proof back through a renaming whose image preserves
lookup. Freshness only needs to pass from old to new assumptions. -/
theorem back (w : Reduced n Γ (t.ren ρ) b q)
    (fr : ∀ x, Clean (.fresh x) Γ → Clean (.fresh x) Δ)
    (v : ∀ i r, Γ[ρ i]? = some r → Δ[i]? = some r) :
    Reduced n Δ t b q := by
  generalize e : t.ren ρ = u at w
  induction w generalizing t ρ Δ with
  | var h =>
    cases t with
    | var i => cases e; exact .var (v i _ h)
    | _ => cases e
  | app _ _ a b =>
    cases t with
    | app => cases e; exact .app (a fr v rfl) (b fr v rfl)
    | _ => cases e
  | lam c l _ ih =>
    cases t with
    | lam =>
      cases e
      apply Reduced.lam c l
      apply ih _ _ rfl
      · intro x f
        obtain ⟨f₀,f₁⟩ := List.forall_mem_cons.mp f
        exact List.forall_mem_cons.mpr ⟨f₀,fr x f₁⟩
      · rintro (_|i) r h
        · exact h
        · exact v i r h
    | _ => cases e
  | gen f cost _ ih => exact .gen (fr _ f) cost (ih fr v e)
  | inst _ le c m ih => exact .inst (ih fr v e) le c m

theorem remove (w : Reduced n (a :: Γ) t.shift b q) : Reduced n Γ t b q :=
  back w (fun _ f => (List.forall_mem_cons.mp f).2) (fun _ _ h => h)

/-- The first d domains can change freely if the term discards
those d inputs. Keep all intervening binders and the entire tail. -/
theorem domains (w : Reduced n Γ (hold d t) a q) (c : Clean (.scope 0) Γ)
    (h : Trim n a) (p : Aligned d a b) (cb : Closed b) (hb : Trim n b) :
    Deriv n Γ (hold d t) b := by
  induction d generalizing a b q with
  | zero => cases p; exact w.forget
  | succ d ih =>
    obtain ⟨r,z,s,g⟩ := Fixed.restore Γ hb cb
    obtain ⟨cr,tr⟩ := s.keep cb hb
    obtain ⟨r',s',v⟩ := mirror s p.symm h
    obtain ⟨_,w'⟩ := Tail.openAll s' c w
    have tr' := (s'.keep (w.forget.closed c) h).2
    apply Redirect.finish g
    cases v with
    | all => cases z
    | arr v =>
      obtain ⟨_,a'⟩ := Relay.bodyAt w'
      have l := ih (remove a') tr'.2 v.symm cr.2 tr.2
      exact .lam cr.1 (l.shift c)

end FrontierResearch.Overlap
