import FrontierResearch.RelayRun

namespace FrontierResearch.Relay
open Term Ty Switch

theorem bodyAt (h : Reduced n Γ (.lam b) (.arr a w) q) :
    ∃ r, Reduced n (a :: Γ) b w r := by
  obtain ⟨_,_,_,_,f,o,g,_⟩ := h.decompose
  cases f with
  | lam _ _ d =>
    cases o
    cases g
    exact ⟨_,d⟩

/-- Give the projection the very domain used by the original redex. -/
theorem encode (pos : 2 ≤ n) (k : Nat) (c : Clean (.scope 0) Γ)
    (f : Reduced n Γ (.lam b) (.arr a w) q) (d : Deriv n Γ u a) :
    Deriv n Γ (pass k b u) w := by
  obtain ⟨_,body⟩ := bodyAt f
  have ca := d.closed c
  have proj := monoFirst (n := n) k c ca
  let X := Ty.arr a (waitFor k a)
  have cx : Closed X := proj.closed c
  have g : Clean (.scope 0) (X :: Γ) := by simp [Clean,cx]; exact c
  have x : Deriv n (X :: Γ) (.var 0) X := .var rfl
  have call := Deriv.app x (d.shift c)
  have fed : Deriv n (X :: Γ) (send k u) a := trailType pos k ca call
  have inside : Deriv n (X :: Γ) (copies k b u) w := by
    have h := body.forget.fill (τ := keep (send k u)) g (properAtom (n := n)) (by
      intro i t e
      rw [subId]
      cases i with
      | zero => obtain rfl : a = t := Option.some.inj e; exact fed
      | succ j => exact .var e)
    rwa [subId] at h
  exact .app (.lam cx (.app (.lam (call.closed g) (inside.shift g)) call)) proj

/-- Use the extra call to recover the old argument even for a constant
body. Restore all other calls at their common first domain. -/
theorem decode (le : n ≤ k+1) (c : Clean (.scope 0) Γ)
    (f : Reduced n Γ (.lam (.app (copies k b u).discard (.app (.var 0) u.shift))) (.arr a w) q)
    (d : Deriv n Γ (first k) a) :
    Deriv n Γ (.app (.lam (returned k b)) u) w := by
  obtain ⟨_,body⟩ := bodyAt f
  have ca := d.closed c
  have g : Clean (.scope 0) (a :: Γ) := by simp [Clean,ca]; exact c
  have l := (firstLocked d c le).2
  obtain ⟨_,_,_,check⟩ := appParts body.forget
  have input := (Route.replace (v := u.shift) .atCall check g rfl l).1
  have arg := input.plug d c
  rw [eraseArgument] at arg
  have ty := arg.closed c
  have g' : Clean (.scope 0) (a.input :: Γ) := by simp [Clean,ty]; exact c
  have p := d.shift (b := a.input) c
  rw [shift,firstRen] at p
  have core := body.contract g .root
  rw [eraseArgument] at core
  have restored := (changeCopies k b u).replay core g rfl l (Δ := a.input :: Γ)
    rfl (by intro j h; cases j with
        | zero => contradiction
        | succ => rfl) g' p
  exact .app (.lam ty restored) arg

/-- When n exceeds the arity, choose the first input at each use
separately. Its type may refer to variables under a lambda. -/
theorem release (hi : k+2 ≤ n) (c : Clean (.scope 0) Γ)
    (f : Reduced n Γ (b.subst (single u)).discard (.arr a w) q)
    (d : Reduced n Γ u a r) : Deriv n Γ (pass k b u) w := by
  have result := (Reduced.app f d).contract c .root
  rw [eraseArgument] at result
  have ca := d.forget.closed c
  have cs := selectorClosed k
  have proj : Deriv n Γ (first k) (selector k) := by
    have y := (projectionType k n).move (ρ := id) (Δ := Γ)
      (by simp [Clean]) (by simp)
    rwa [renId] at y
  have g : Clean (.scope 0) (selector k :: Γ) := by simp [Clean,cs]; exact c
  have p : Deriv n (selector k :: Γ) (.var 0) (selector k) := .var rfl
  have witness := Deriv.app (startCall p hi ca) (d.forget.shift c)
  have y := (insertCopies k b u).replay (result.shift (b := selector k) c) g rfl hi
  exact .app (.lam cs (.app (.lam (witness.closed g) (y.shift g)) witness)) proj

/-- Recover the ordinary contractum and the retained input in the
same surroundings. No restriction on the arity is needed. -/
theorem retainInput (c : Clean (.scope 0) Γ)
    (f : Reduced n Γ (.lam (.app (copies k b u).discard (.app (.var 0) u.shift))) (.arr a w) q)
    (d : Deriv n Γ (first k) a) :
    ∃ t, Deriv n Γ t w ∧ Run t (retain b u) := by
  obtain ⟨_,body⟩ := bodyAt f
  have ca := d.closed c
  have g : Clean (.scope 0) (a :: Γ) := by simp [Clean,ca]; exact c
  obtain ⟨_,_,_,check⟩ := appParts body.forget
  obtain ⟨_,_,_,input⟩ := appParts check
  have arg := input.plug d c
  rw [eraseArgument] at arg
  have core := body.contract g .root
  rw [eraseArgument] at core
  have v := core.plug d c
  exact ⟨_,.app (.lam (arg.closed c) (v.shift c)) arg,(runCopies k b u).shifted.lam.fn⟩

/-- The side to compare with is chosen by a single inequality. -/
inductive Move (k n : Nat) : Term → Term → Prop where
  | hold : n ≤ k+1 → Move k n (.app (.lam b) u) (pass k b u)
  | free : k+2 ≤ n → Move k n (retain b u) (pass k b u)
  | lam : Move k n t r → Move k n (.lam t) (.lam r)
  | fn : Move k n t r → Move k n (.app t u) (.app r u)
  | arg : Move k n t r → Move k n (.app u t) (.app u r)

theorem forward (pos : 2 ≤ n) (d : Reduced n Γ t a q) (c : Clean (.scope 0) Γ)
    (s : Move k n t r) : Deriv n Γ r a := by
  induction d generalizing r with
  | var => cases s
  | lam cl _ _ ih =>
    cases s with
    | lam w => exact .lam cl (ih (by simp [Clean,cl]; exact c) w)
  | app f u l h =>
    cases s with
    | hold => exact encode pos k c f u.forget
    | free hi => exact release hi c f u
    | fn w => exact .app (l c w) u.forget
    | arg w => exact .app f.forget (h c w)
  | gen fr _ _ ih => exact .gen fr (ih c s)
  | inst _ m cl _ ih => exact .inst (ih c s) m cl

/-- Delay the final ordinary contractions until the proof above the
selected redex has been rebuilt in the original surrounding context. -/
theorem backward (d : Reduced n Γ r a q) (c : Clean (.scope 0) Γ)
    (s : Move k n t r) : ∃ u, Deriv n Γ u a ∧ Run u t := by
  induction d generalizing t with
  | var => cases s
  | lam cl _ _ ih =>
    cases s with
    | lam w =>
      obtain ⟨_,b,h⟩ := ih (by simp [Clean,cl]; exact c) w
      exact ⟨_,.lam cl b,h.lam⟩
  | app f u l h =>
    cases s with
    | hold le => exact ⟨_,decode le c f u.forget,(restore k _).lam.fn⟩
    | free => exact retainInput c f u.forget
    | fn w =>
      obtain ⟨_,b,p⟩ := l c w
      exact ⟨_,.app b u.forget,p.fn⟩
    | arg w =>
      obtain ⟨_,b,p⟩ := h c w
      exact ⟨_,.app f.forget b,p.arg⟩
  | gen fr _ _ ih =>
    obtain ⟨_,b,p⟩ := ih c s
    exact ⟨_,.gen fr b,p⟩
  | inst _ m cl _ ih =>
    obtain ⟨_,b,p⟩ := ih c s
    exact ⟨_,.inst b m cl,p⟩

theorem Move.iff (s : Move k n t r) (pos : 2 ≤ n) :
    Typable n t ↔ Typable n r := by
  constructor
  · rintro ⟨_,_,c,d⟩
    obtain ⟨_,q⟩ := normalize d c
    exact ⟨_,_,pruneClean c,forward pos q (pruneClean c) s⟩
  · rintro ⟨_,_,c,d⟩
    obtain ⟨_,q⟩ := normalize d c
    obtain ⟨u,b,_,p⟩ := backward q (pruneClean c) s
    exact Typable.steps ⟨_,_,pruneClean c,b⟩ p

/-- One selected occurrence, including capture by the surrounding
lambdas (the free indices of the selected term already refer to them). -/
inductive Context where
  | hole
  | lam (c : Context)
  | fn (c : Context) (v : Term)
  | arg (v : Term) (c : Context)

def Context.fill (t : Term) : Context → Term
  | .hole => t
  | .lam c => .lam (c.fill t)
  | .fn c v => .app (c.fill t) v
  | .arg v c => .app v (c.fill t)

theorem Move.inside (s : Move k n t r) (c : Context) :
    Move k n (c.fill t) (c.fill r) := by
  induction c with
  | hole => exact s
  | lam _ ih => exact .lam ih
  | fn _ _ ih => exact .fn ih
  | arg _ _ ih => exact .arg ih

/-- In *every* context this program switches at arity + 1 between
the original redex and its ordinary result with the lost input retained. -/
theorem threshold (pos : 2 ≤ n) (k : Nat) (c : Context) (b u : Term) :
    Typable n (c.fill (pass k b u)) ↔
      if n ≤ k+1 then Typable n (c.fill (.app (.lam b) u))
      else Typable n (c.fill (retain b u)) := by
  split
  · rename_i le
    exact ((Move.hold le).inside c |>.iff pos).symm
  · have hi : k+2 ≤ n := by omega
    exact ((Move.free hi).inside c |>.iff pos).symm

/-- The switch cannot happen at a smaller arity, even for closed inputs. -/
theorem sharp (hi : k+2 ≤ n) :
    Typable n (pass k (.app (.var 0) (.var 0)) (first n)) ∧
      ¬ Typable n (.app dup (first n)) := by
  have pos : 2 ≤ n := by omega
  have c : Clean (.scope 0) [] := by simp [Clean]
  have p : Typable n (first n) := ⟨[],_,c,projectionType n n⟩
  have pp : Typable n (.app (first n) (first n)) :=
    ⟨[],_,c,.app (monoFirst n c (selectorClosed n)) (projectionType n n)⟩
  refine ⟨(Move.free hi).iff pos |>.mp ?_,fun d => ?_⟩
  · exact (erasing (by omega)).mpr ⟨pp,p⟩
  · have := (projectionOrder n n).mp d
    omega

/-- Omitting the extra call would lose an obligation for every n. -/
theorem erasureControl (pos : 2 ≤ n) (k : Nat) :
    ¬ Typable n (pass k ident (.app dup (first n))) ∧
      Typable n (.app (.lam (copies k ident (.app dup (first n)))) (first k)) := by
  have bad : ¬ Typable n (.app dup (first n)) := by
    intro d
    have := (projectionOrder n n).mp d
    omega
  constructor
  · intro d
    by_cases l : n ≤ k+1
    · exact bad (((Move.hold l).iff pos).mpr d).argument
    · have hi : k+2 ≤ n := by omega
      exact bad (((Move.free hi).iff pos).mpr d).argument
  · exact ⟨[],_,by simp [Clean],.app (.lam (selectorClosed k)
      (.lam (a := .atom 0) True.intro (.var rfl))) (projectionType k n)⟩

end FrontierResearch.Relay
