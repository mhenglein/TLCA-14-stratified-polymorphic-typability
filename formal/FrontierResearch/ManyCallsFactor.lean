import FrontierResearch.ManyCallsJoint

namespace FrontierResearch.ManyCalls
open Term Ty Word Difference Switch

theorem rebuild (row : Row n m a vs)
    (entries : ∀ i, i < m → ∃ b, vs[i]? = some b ∧ Deriv n Γ (first k) b)
    (f : Deriv n Γ t a) :
    ∃ r, Deriv n Γ (give m t (fun _ => first k)) r := by
  induction row generalizing t with
  | done => exact ⟨_,f⟩
  | @take b x j m vs a o h ih =>
    obtain ⟨_,e,d⟩ := entries m (by omega)
    simp [h.length] at e
    cases e
    refine ih ?_ (Redirect.replay o (.app f d))
    intro i hi
    obtain ⟨_,p,q⟩ := entries i (by omega)
    rw [List.getElem?_append_left (by rwa [h.length])] at p
    exact ⟨_,p,q⟩

/-- Factor a neutral spine through the receiver without inserting
a redex in the term under test. -/
theorem factor (d : Reduced n Γ (give m t (fun _ => first k)) b q)
    (c : Clean (.scope 0) Γ) :
    ∃ a r, Deriv n Γ t a ∧ Deriv n Γ (probe m k) (.arr a r) := by
  obtain ⟨a,_,vs,f,row,e⟩ := Difference.extract d
  have s (i : Nat) (h : i < m) :
      ∃ b, vs[i]? = some b ∧ Deriv n (a :: Γ) (first k) b := by
    obtain ⟨b,p,v⟩ := e i h
    have u : Deriv n (a :: Γ) (first k).shift b := v.shift c
    rw [shift,firstRen] at u
    exact ⟨_,p,u⟩
  obtain ⟨_,z⟩ := rebuild row s (.var (i := 0) rfl)
  exact ⟨_,_,f.forget,.lam (f.forget.closed c) z⟩

/-- A family can advance each entry independently in a single round.
The receiver and all the entries are normalized in the same round. -/
theorem advance (h : Joint n f g v)
    (s : ∀ e ∈ g, ∃ p, Beta (v e) p (w e)) : Joint n f g w := by
  obtain ⟨_,_,_,c,d,q⟩ := h
  obtain ⟨_,p⟩ := normalize d c
  refine ⟨_,_,_,pruneClean c,p.forget,?_⟩
  intro e i
  obtain ⟨_,r⟩ := normalize (q _ i) c
  obtain ⟨_,b⟩ := s e i
  exact r.contract (pruneClean c) b

theorem restore (k i : Nat) (σ : Nat × Nat → Nat → Term)
    (h : Joint n f g (fun e => trail k ((delay i k).subst (σ e)))) :
    Joint n f g (fun e => σ e i) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    refine ih (advance h ?_)
    intro e _
    have z : (delay i (k+1)).subst (σ e) = ((delay i k).subst (σ e)).discard := by
      rw [delay,subst,← delayMap i (i+1) k Nat.succ rfl]
      rw [renSub _ (τ := σ e) (π := Nat.succ) (fun _ => rfl)]
    have b := Beta.root (b := ((delay i k).subst (σ e)).shift) (u := ident)
    rw [eraseArgument] at b
    rw [z,trail]
    exact trailStep k b

theorem unwrap (k : Nat)
    (h : Joint n f g (fun e => trail k (.app (first k) (v e)))) :
    Joint n f g v := by
  refine restore k 0 (fun e => single (v e)) (advance h ?_)
  intro e _
  exact trailStep k (Beta.root (b := delay 0 k) (u := v e))

end FrontierResearch.ManyCalls
