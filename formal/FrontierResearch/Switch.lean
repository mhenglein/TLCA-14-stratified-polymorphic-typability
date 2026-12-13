import FrontierResearch.Exchange

namespace FrontierResearch.Switch
open Term Ty

/-- Feed j identities in order. -/
def trail : Nat → Term → Term
  | 0, t => t
  | j+1, t => trail j (.app t ident)

def active (k : Nat) (h v : Term) :=
  h.shift.shift.app (trail k (.app (.var 0) v.shift.shift))

/-- f is a fresh free variable. The inputs h, u, v may have shared
free variables. Shift them across both f and x. -/
def pair (k : Nat) (h u v : Term) :=
  Term.app (.lam (.app (.app (.var 1) (.app (.var 0) u.shift.shift))
    (active k h v))) (first k)

def test (k : Nat) (h u v : Term) :=
  Term.lam (.app (.lam ident) (pair k h u v))

theorem trailRoute (j : Nat) (p : Route u v a b) : Route u v (trail j a) (trail j b) := by
  induction j generalizing a b with
  | zero => exact p
  | succ j ih => exact ih (.left p)

theorem switch (le : n ≤ k+1) : SwapStep n (pair k h u v) (pair k h v u) :=
  .root le (.both (.right .atCall) (.right (trailRoute k .atCall)))

theorem withoutWrapper (pos : 1 ≤ n) : Typable n (test k h u v) ↔ Typable n (pair k h u v) := by
  have i : Typable n ident := ⟨[],_,by simp [Clean],
    .lam (a := .atom 0) True.intro (.var rfl)⟩
  exact (abstractBody pos).trans ((erasing (t := ident) pos).trans
    ⟨And.right,fun z => ⟨i,z⟩⟩)

theorem delayMap (i j k : Nat) (ρ : Nat → Nat) (e : ρ i = j) :
    (delay i k).ren ρ = delay j k := by
  induction k generalizing i j ρ with
  | zero => simp [delay,ren,e]
  | succ k ih => rw [delay,ren,delay,ih (i+1) (j+1) _ (by simp [liftIndex,e])]

theorem trailStep (k : Nat) (b : Beta t p u) :
    ∃ q, Beta (trail k t) q (trail k u) := by
  induction k generalizing t p u with
  | zero => exact ⟨_,b⟩
  | succ _ ih => exact ih (.fn b)

theorem expose (k i : Nat) (σ : Nat → Term)
    (d : Typable n (.app h (trail k ((delay i k).subst σ)))) :
    Typable n (.app h (σ i)) := by
  induction k generalizing i σ with
  | zero => exact d
  | succ k ih =>
    have e : (delay i (k+1)).subst σ = ((delay i k).subst σ).discard := by
      rw [delay,subst,← delayMap i (i+1) k Nat.succ rfl]
      rw [renSub _ (τ := σ) (π := Nat.succ) (fun _ => rfl)]
    rw [e,trail] at d
    have b : Beta (.app ((delay i k).subst σ).discard ident) [] ((delay i k).subst σ) := by
      have x := Beta.root (b := ((delay i k).subst σ).shift) (u := ident)
      rwa [eraseArgument] at x
    obtain ⟨_,s⟩ := trailStep k b
    exact ih i σ (d.step (.arg s))

theorem trailSub (k : Nat) (t : Term) (σ : Nat → Term) :
    (trail k t).subst σ = trail k (t.subst σ) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [trail,trail,ih]; rfl

theorem extract (pos : 1 ≤ n) (d : Typable n (pair k h u v)) :
    Typable n (.app h v) := by
  have q := (d.step .root).argument
  change Typable n ((active k h v).subst (single (first k))) at q
  rw [active,subst,eraseArgument,trailSub,subst,eraseArgument] at q
  obtain ⟨_,s⟩ := trailStep k (Beta.root (b := delay 0 k) (u := v.shift))
  have t := expose k 0 (single v.shift) (q.step (.arg s))
  exact discardBody pos ((abstractBody pos).mpr (show Typable n (Term.app h v).shift from t))

theorem bothUses (pos : 1 ≤ n) (le : n ≤ k+1) (d : Typable n (test k h u v)) :
    Typable n (.app h u) ∧ Typable n (.app h v) := by
  have a := (withoutWrapper pos).mp d
  exact ⟨extract pos (a.swap (switch le)),extract pos a⟩

theorem monoFirst (k : Nat) (c : Clean (.scope 0) Γ) (b : Closed a) :
    Deriv n Γ (first k) (.arr a (waitFor k a)) := by
  suffices ∀ i Δ, Clean (.scope 0) Δ → Δ[i]? = some a →
      Deriv n Δ (delay i k) (waitFor k a) by
    exact .lam b (this 0 _ (by simp [Clean,b]; exact c) rfl)
  induction k with
  | zero => exact fun _ _ _ e => .var e
  | succ k ih =>
    intro i Δ cl e
    have p := (ih i Δ cl e).discard cl
    unfold Term.discard shift at p
    rwa [delayMap i (i+1) k Nat.succ rfl] at p

theorem trailType (pos : 2 ≤ n) (k : Nat) (c : Closed a)
    (d : Deriv n Γ t (waitFor k a)) : Deriv n Γ (trail k t) a := by
  induction k generalizing t with
  | zero => exact d
  | succ k ih =>
    have i : Deriv n Γ ident (.arr (.atom 0) (.atom 0)) :=
      .lam True.intro (.var rfl)
    exact ih (.app (skipCall (a := .arr (.atom 0) (.atom 0)) d pos c ⟨True.intro,True.intro⟩) i)

theorem build (pos : 2 ≤ n) (g : Clean (.scope 0) Γ)
    (f : Deriv n Γ h (.arr b c)) (l : Deriv n Γ u a) (r : Deriv n Γ v b)
    (p : Deriv n (bottom :: Γ) (first k) s)
    (tu : Deriv n (s :: bottom :: Γ) (.var 0) (.arr a (waitFor k a)))
    (tv : Deriv n (s :: bottom :: Γ) (.var 0) (.arr b (waitFor k b))) :
    Typable n (test k h u v) := by
  have g' : Clean (.scope 0) (bottom :: Γ) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | m
    · exact Nat.zero_lt_one
    · exact g z m
  have x := l.closed g
  have y := r.closed g
  have z := (f.closed g).2
  have l' := Deriv.app tu ((l.shift g).shift g')
  have r' := trailType pos k y (.app tv ((r.shift g).shift g'))
  have q := Deriv.app (((f.shift g).shift (b := s) g')) r'
  have j : Deriv n (s :: bottom :: Γ) (.var 1) bottom := .var rfl
  have i : Deriv n (s :: bottom :: Γ) (.var 1)
      (.arr (waitFor k a) (.arr c bottom)) :=
    fromLeaf j (by omega) ⟨waitClosed k x,z,Nat.zero_lt_one⟩
  exact (withoutWrapper (by omega)).mpr
    ⟨_,_,g',.app (.lam (p.closed g') (.app (.app i l') q)) p⟩

theorem twin (k : Nat) (pos : 2 ≤ n) :
    Typable n (test k h v v) ↔ Typable n (.app h v) := by
  refine ⟨fun d => extract (by omega) ((withoutWrapper (by omega)).mp d),?_⟩
  rintro ⟨Γ,_,g,d⟩
  obtain ⟨b,_,f,x⟩ := appParts d
  have l : Clean (.scope 0) (bottom :: Γ) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | m
    · exact Nat.zero_lt_one
    · exact g z m
  exact build pos g f x x (monoFirst k l (x.closed g)) (.var rfl) (.var rfl)

theorem independent (le : k+2 ≤ n) :
    Typable n (test k h u v) ↔ Typable n u ∧ Typable n (.app h v) := by
  have pos : 1 ≤ n := by omega
  constructor
  · intro d
    have p := (withoutWrapper pos).mp d
    have z := p.function.body.function.argument.argument
    have strip : ∀ t, Typable n t.shift → Typable n t :=
      fun _ h => discardBody pos ((abstractBody pos).mpr h)
    exact ⟨strip u (strip _ z),extract pos p⟩
  · rintro ⟨u',hv⟩
    obtain ⟨Γ,_,_,g,l,d⟩ := commonContext pos u' hv
    obtain ⟨_,_,f,r⟩ := appParts d
    have q : Deriv n (bottom :: Γ) (first k) (selector k) := by
      have t := (projectionType k n).move (ρ := id) (Δ := bottom :: Γ)
        (by simp [Clean]) (by simp)
      rwa [renId] at t
    have w : Deriv n (selector k :: bottom :: Γ) (.var 0) (selector k) := .var rfl
    exact build (by omega) g f l r q (startCall w le (l.closed g)) (startCall w le (r.closed g))

/-- A passive m-argument projection adds exactly the threshold m+1
to the active test of an arbitrary open input. -/
theorem threshold (k : Nat) (v : Term) (pos : 2 ≤ n) :
    Typable n (test k dup (first k) v) ↔ k+2 ≤ n ∧ Typable n (.app dup v) := by
  by_cases le : k+2 ≤ n
  · rw [independent le]
    have h : Typable n (first k) := ⟨[],_,by simp [Clean],projectionType k n⟩
    simp [h,le]
  · have l : n ≤ k+1 := by omega
    exact ⟨fun d => (le ((projectionOrder k n).mp
      (bothUses (by omega) l d).1)).elim,fun h => (le h.1).elim⟩

/-- The arity restriction on the permutation is sharp, even if we
test it only in this one pattern of calls, with D as receiver. -/
theorem exactSwap (k n : Nat) :
    (∀ u v, Typable n (test k dup u v) ↔ Typable n (test k dup v u)) ↔ n ≤ k+1 := by
  constructor
  · intro perm
    by_cases le : n ≤ k+1
    · exact le
    have hi : k+2 ≤ n := by omega
    have yes : Typable n (test k dup (first n) ident) := by
      exact (independent hi).mpr
        ⟨⟨[],_,by simp [Clean],projectionType n n⟩,monotone (by omega) orderTwo⟩
    have no := ((independent hi).mp ((perm _ _).mp yes)).2
    have := (projectionOrder n n).mp no
    omega
  · intro le u v
    exact (SwapStep.body (.arg (switch (h := dup) (u := u) (v := v) le))).iff

end FrontierResearch.Switch
