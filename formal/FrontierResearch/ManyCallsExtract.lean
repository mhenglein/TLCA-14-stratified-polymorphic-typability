import FrontierResearch.ManyCallsTerm

namespace FrontierResearch.ManyCalls
open Term Ty Word Difference Switch Hide

theorem passiveAt (d : Deriv n Γ (passives m g) b) (c : Clean (.scope 0) Γ)
    (q : Γ[1]? = some a) (l : Locked n a) :
    ∀ e ∈ g, Deriv n Γ (entry m e) a.input := by
  induction g generalizing b with
  | nil => simp
  | cons e g ih =>
    obtain ⟨_,_,f,v⟩ := appParts d
    obtain ⟨_,_,h,u⟩ := appParts v
    intro i hi
    rcases List.mem_cons.mp hi with rfl | t
    · rw [← sameInput h c q l]
      exact u
    exact ih f _ t

theorem changeHead (k : Nat) (d : Deriv n Γ (trail k t) b)
    (s : ∀ a, Deriv n Γ t a → Deriv n Γ u a) : Deriv n Γ (trail k u) b := by
  induction k generalizing t u with
  | zero => exact s _ d
  | succ k ih =>
    exact ih d (fun _ v => Column.changeApp v (fun _ h => h) (fun f w => .app (s _ f) w))

/-- Replace the selector variable at this entry, retaining the
whole type of the head before the block of projections. -/
theorem putSelector (k : Nat) (c : Clean (.scope 0) Γ) (q : Γ[1]? = some a)
    (p : Deriv n Γ (first k) a) (t : Scoped 0 v)
    (d : Deriv n Γ (trail k (.app (.var 1) v)) b) :
    Deriv n Γ (trail k (.app (first k) v)) b := by
  let σ (i : Nat) : Term := if i = 1 then first k else .var i
  have y := d.fill (τ := σ) c properAtom (by
    intro i b e
    rw [subId]
    by_cases h : i = 1
    · subst i
      rw [q] at e
      cases e
      exact p
    · rw [show σ i = .var i from if_neg h]
      exact .var e)
  rw [trailSub,subst,subst,t.keepSub (by simp),subId] at y
  exact y

theorem pass (p : Fits m g) (pos : n ≤ k+1)
    (c : Clean (.scope 0) Γ) (q : Γ[1]? = some a) (s : Deriv n Γ (first k) a)
    (d : Reduced n Γ (.app (passives m g) (active m k (.var 1))) b y) :
    Joint n (probe m k) g (entry m) := by
  obtain ⟨_,_,_,_,w,_,_,_⟩ := d.decompose
  cases w with
  | app f v =>
    have l := (firstLocked s c pos).2
    have inputs := passiveAt f.forget c q l
    obtain ⟨_,_,head,h⟩ := factor v c
    refine unwrap k ⟨_,_,_,c,h,?_⟩
    intro e he
    apply putSelector k c q s (tableForm (atEdge p he)).1
    apply changeHead k head
    intro _ w
    refine Column.changeApp w (fun _ h => h) ?_
    intro b r d _
    apply Deriv.app d
    have eq : b = a.input := sameInput d c q l
    rw [eq]
    exact inputs e he

theorem lift (d : Deriv n Γ (first k) a) (c : Clean (.scope 0) Γ) (b : Ty) :
    Deriv n (b :: Γ) (first k) a := by
  have v : Deriv n (b :: Γ) (first k).shift a := d.shift c
  rwa [shift,firstRen] at v

theorem requireJoint (p : Fits m g) (l : n ≤ k+1) (ok : Typable n (test m k g)) :
    Joint n (probe m k) g (entry m) := by
  obtain ⟨_,_,c,d⟩ := ok
  obtain ⟨_,_,f,u⟩ := appParts d
  obtain ⟨_,x⟩ := normalize f c
  obtain ⟨_,z⟩ := normalize u c
  obtain ⟨_,v⟩ := Relay.bodyAt x
  obtain ⟨_,_,_,_,b,_,_,_⟩ := v.decompose
  cases b with
  | lam cl _ r =>
    have cg := pruneClean (n := n) c
    have g := List.forall_mem_cons.mpr ⟨z.forget.closed cg,cg⟩
    exact pass p l (List.forall_mem_cons.mpr ⟨cl,g⟩) rfl
      (lift (lift z.forget cg _) g _) r

end FrontierResearch.ManyCalls
