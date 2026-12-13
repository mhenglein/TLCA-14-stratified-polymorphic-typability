import FrontierResearch.RelayProof

namespace FrontierResearch.Only
open Term Ty Relay Switch

/-- Equivalence at fixed order in all surrounding terms. -/
def SameAt (n : Nat) (t u : Term) :=
  ∀ c : Context, Typable n (c.fill t) ↔ Typable n (c.fill u)

theorem SameAt.refl (t : Term) : SameAt n t t := fun _ => Iff.rfl

theorem SameAt.trans (e : SameAt n t u) (g : SameAt n u v) : SameAt n t v :=
  fun c => (e c).trans (g c)

def extend (f : Context) : Context → Context
  | .hole => f
  | .lam c => .lam (extend f c)
  | .fn c v => .fn (extend f c) v
  | .arg v c => .arg v (extend f c)

theorem extendFill (f c : Context) (t : Term) :
    (extend f c).fill t = c.fill (f.fill t) := by
  induction c <;> simp_all [extend,Context.fill]

theorem SameAt.inside (e : SameAt n t u) (c : Context) : SameAt n (c.fill t) (c.fill u) := by
  intro d
  simpa only [extendFill] using e (extend c d)

theorem SameAt.lam (e : SameAt n t u) : SameAt n (.lam t) (.lam u) :=
  e.inside (.lam .hole)

theorem SameAt.app (e : SameAt n t u) (g : SameAt n v w) :
    SameAt n (.app t v) (.app u w) :=
  (e.inside (.fn .hole v)).trans (g.inside (.arg u .hole))

/-- A local proof can defer ordinary beta steps until after rebuilding
the original surrounding derivation. -/
def Converts (n : Nat) (t u : Term) :=
  ∀ ⦃Γ a q⦄, Reduced n Γ t a q → Clean (.scope 0) Γ → ∃ r, Deriv n Γ r a ∧ Run r u

theorem Converts.inside (h : Converts n t u) (c : Context) :
    Converts n (c.fill t) (c.fill u) := by
  intro Γ a q d cl
  generalize eq : c.fill t = v at d
  induction d generalizing c with
  | var e =>
    cases c with
    | hole => cases eq; exact h (.var e) cl
    | _ => cases eq
  | lam x m b ih =>
    cases c with
    | hole => cases eq; exact h (.lam x m b) cl
    | lam c =>
      cases eq
      obtain ⟨_,r,p⟩ := ih c (by simp [Clean,x]; exact cl) rfl
      exact ⟨_,.lam x r,p.lam⟩
    | _ => cases eq
  | app f v l r =>
    cases c with
    | hole => cases eq; exact h (.app f v) cl
    | lam => cases eq
    | fn c w =>
      cases eq
      obtain ⟨_,b,p⟩ := l c cl rfl
      exact ⟨_,.app b v.forget,p.fn⟩
    | arg w c =>
      cases eq
      obtain ⟨_,b,p⟩ := r c cl rfl
      exact ⟨_,.app f.forget b,p.arg⟩
  | gen fr _ _ ih =>
    obtain ⟨_,b,p⟩ := ih c cl eq
    exact ⟨_,.gen fr b,p⟩
  | inst _ co z _ ih =>
    obtain ⟨_,b,p⟩ := ih c cl eq
    exact ⟨_,.inst b co z,p⟩

theorem Converts.use (h : Converts n t u) (c : Context) (d : Typable n (c.fill t)) :
    Typable n (c.fill u) := by
  obtain ⟨_,_,cl,p⟩ := d
  obtain ⟨_,q⟩ := normalize p cl
  obtain ⟨r,d,_,w⟩ := h.inside c q (pruneClean cl)
  exact Typable.steps ⟨_,_,pruneClean cl,d⟩ w

def dropCall (k : Nat) (y z : Term) :=
  Term.app (.lam (trail k (.app (.app (.var 0) y.shift) z.shift))) (first (k+1))

theorem runDrop (k : Nat) (y z : Term) : Run (dropCall k y z) y := by
  unfold dropCall
  refine (Run.one Beta.root).trans ?_
  rw [trailSub,subst,subst,eraseArgument,eraseArgument]
  obtain ⟨_,p⟩ := trailStep k (Beta.fn (u := z) (Beta.root (b := delay 0 (k+1)) (u := y)))
  refine (Run.one p).trans ?_
  have eq : (delay 0 (k+1)).subst (single y) = ((delay 0 k).subst (single y)).discard := by
    rw [delay,subst,← delayMap 0 1 k Nat.succ rfl]
    rw [renSub _ (τ := single y) (π := Nat.succ) (fun _ => rfl)]
  rw [eq]
  have s := Beta.root (b := ((delay 0 k).subst (single y)).shift) (u := z)
  rw [eraseArgument] at s
  obtain ⟨_,r⟩ := trailStep k s
  exact (Run.one r).trans (follow k 0 (single y))

theorem project (pos : 2 ≤ n) (k : Nat) (c : Clean (.scope 0) Γ)
    (d : Deriv n Γ y a) (e : Deriv n Γ z b) : Deriv n Γ (dropCall k y z) a := by
  have ca := d.closed c
  have p := monoFirst (n := n) (k+1) c ca
  let X := Ty.arr a (waitFor (k+1) a)
  have cx : Closed X := p.closed c
  have q : Deriv n (X :: Γ) (.var 0) X := .var rfl
  have s := skipCall (.app q (d.shift c)) pos ca (e.closed c)
  exact .app (.lam cx (trailType pos k ca (.app s (e.shift c)))) p

theorem trailBase (k : Nat) (d : Deriv n Γ (trail k t) a) : ∃ w, Deriv n Γ t w := by
  induction k generalizing t with
  | zero => exact ⟨_,d⟩
  | succ _ ih =>
    obtain ⟨_,b⟩ := ih d
    obtain ⟨_,_,f,_⟩ := appParts b
    exact ⟨_,f⟩

/-- The erasing application can itself use a projection as its only
immediate redex argument. -/
theorem dropForward (pos : 2 ≤ n) (k : Nat) (y z : Term) :
    Converts n (.app y.discard z) (dropCall k y z) := by
  intro Γ a q d c
  have body := d.contract c .root
  rw [eraseArgument] at body
  obtain ⟨_,_,_,arg⟩ := appParts d.forget
  exact ⟨_,project pos k c body arg,.refl _⟩

theorem dropBack (k : Nat) (y z : Term) : Converts n (dropCall k y z) (.app y.discard z) := by
  intro Γ a q d c
  obtain ⟨_,_,_,_,s,_,_,_⟩ := d.decompose
  cases s with
  | app f x =>
    obtain ⟨_,b⟩ := bodyAt f
    obtain ⟨_,p⟩ := trailBase k b.forget
    obtain ⟨_,_,_,v⟩ := appParts p
    have h := v.plug x.forget c
    rw [eraseArgument] at h
    exact ⟨_,.app (.lam (h.closed c) (d.forget.shift c)) h,(runDrop k y z).shifted.lam.fn⟩

theorem dropSame (pos : 2 ≤ n) (k : Nat) (y z : Term) :
    SameAt n (.app y.discard z) (dropCall k y z) :=
  fun c => ⟨(dropForward pos k y z).use c,(dropBack k y z).use c⟩

end FrontierResearch.Only
