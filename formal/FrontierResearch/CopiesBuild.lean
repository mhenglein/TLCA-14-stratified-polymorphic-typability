import FrontierResearch.CopiesInput

namespace FrontierResearch.Copies
open Ty Term Overlay

open Switch

def ans := Ty.arr bottom bottom
def poly := Ty.all (.arr (.ref 0) (.ref 0))

/-- A true bit leaves the choice with the enclosing call. At false
the two uses of the parameter are independent. -/
def offer : Bool → Ty
  | true => .all (.arr (.arr (.ref 0) (.ref 0)) ans)
  | false => .arr poly ans

def param : Bool → Ty → Ty
  | true, a => .arr a a
  | false, _ => poly

def box (k : Nat) (v : Bool) := Ty.arr (offer v) (waitFor k (offer v))

def Pass (k : Nat) (Γ : List Ty) (t : Term) := ∃ b, Deriv (k+1) Γ t b

structure ContextOK (k : Nat) (Γ : List Ty) (o : Nat) : Prop where
  high : 3 ≤ k+1
  clean : Clean (.scope 0) Γ
  any : Γ[o]? = some bottom

def Has (k : Nat) (Γ : List Ty) (i : Nat) (v : Bool) := Γ[i]? = some (box k v)

theorem hasNext (h : Has k Γ i v) (a : Ty) : Has k (a::Γ) (i+1) v := h

theorem ctxNext (c : ContextOK k Γ o) (d : Closed a) : ContextOK k (a::Γ) (o+1) :=
  ⟨c.high,List.forall_mem_cons.mpr ⟨d,c.clean⟩,c.any⟩

theorem clBottom : Closed bottom := Nat.zero_lt_one
theorem clPoly : Closed poly := ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩

theorem clOffer (v) : Closed (offer v) := by
  cases v
  · exact ⟨clPoly,clBottom,clBottom⟩
  · exact ⟨⟨Nat.zero_lt_one,Nat.zero_lt_one⟩,weaken clBottom (Nat.zero_le 1),weaken clBottom (Nat.zero_le 1)⟩

theorem clParam (v) (h : Closed a) : Closed (param v a) := by
  cases v
  · exact clPoly
  · exact ⟨h,h⟩

theorem clBox (k v) : Closed (box k v) := ⟨clOffer _,waitClosed _ (clOffer _)⟩

theorem anyType (c : ContextOK k Γ o) (h : Closed a) :
    Deriv (k+1) Γ (.var o) a := fromLeaf (.var c.any) (by omega) h

theorem identAt (h : Closed a) : Deriv n Γ ident (.arr a a) := .lam h (.var rfl)

theorem identPoly (n : Nat) (Γ : List Ty) : Deriv n Γ ident poly := by
  obtain ⟨x,f⟩ := pickFresh Γ
  have d := Deriv.gen f (identAt (n := n) (a := .atom x) True.intro)
  simpa only [Ty.close,if_true,poly] using d

theorem identParam (v) (h : Closed a) : Deriv n Γ ident (param v a) := by
  cases v
  · exact identPoly _ _
  · exact identAt h

theorem openPoly (d : Deriv (k+1) Γ t poly) (pos : 2 ≤ k+1) (h : Closed a) :
    Deriv (k+1) Γ t (.arr a a) :=
  .inst (b := .arr (.ref 0) (.ref 0)) (u := a) d pos h

theorem readOffer (c : ContextOK k Γ o) (e : Has k Γ i v) :
    Deriv (k+1) Γ (read k o i) (offer v) :=
  trailType (by have := c.high; omega) k (clOffer v)
    (.app (Deriv.var (a := box k v) e) (anyType c (clOffer _)))

theorem offerAt (c : ContextOK k Γ o) (e : Has k Γ i v) (h : Closed a) :
    Deriv (k+1) Γ (read k o i) (.arr (param v a) ans) := by
  cases v with
  | false => exact readOffer c e
  | true =>
    exact .inst (b := .arr (.arr (.ref 0) (.ref 0)) ans) (u := a) (readOffer c e) c.high h

theorem buildFn (c : ContextOK k Γ o) (h : Closed a) (p : Pass k (a::Γ) t) :
    Deriv (k+1) Γ (testFn t) (.arr a ans) := by
  obtain ⟨_,d⟩ := p
  exact .lam h (keep (ctxNext c h).clean (identAt clBottom) d)

theorem buildOuter (c : ContextOK k Γ o) (e : Has k Γ i v)
    (ok : ∀ a, Closed a → Pass k (param v a::Γ) t) : Pass k Γ (outer i t) := by
  suffices d : Deriv (k+1) Γ (testFn t) (offer v) from
    ⟨_,.app (Deriv.var (a := box k v) e) d⟩
  cases v with
  | false => exact buildFn c clPoly (ok bottom clBottom)
  | true =>
    obtain ⟨x,f⟩ := pickFresh Γ
    have d := buildFn c (clParam true (a := .atom x) True.intro) (ok (.atom x) True.intro)
    have g := Deriv.gen f d
    simpa only [Ty.close,if_true,param,ans,bottom,offer] using g

/-- Exposing an inner scope gives an arbitrary rigid atom in the
false case. In the true case choose bottom at the enclosing call. -/
def value : Bool → Ty → Ty
  | true, _ => bottom
  | false, a => a

theorem clValue (v) (h : Closed a) : Closed (value v a) := by
  cases v
  · exact h
  · exact clBottom

theorem buildInner (c : ContextOK k Γ o) (e : Has k Γ i v)
    (ok : ∀ a, Closed a → Pass k (value v a::Γ) t) : Pass k Γ (inner k o i t) := by
  have make (a : Ty) (h : Closed a) :
      Deriv (k+1) Γ (.lam (guardTerm (.var 0) t)) (.arr (value v a) (value v a)) := by
    obtain ⟨_,d⟩ := ok a h
    exact .lam (clValue v h) (keep (ctxNext c (clValue v h)).clean (.var rfl) d)
  cases v with
  | true => exact ⟨_,.app (offerAt c e clBottom) (make _ clBottom)⟩
  | false =>
    obtain ⟨x,f⟩ := pickFresh Γ
    have g := Deriv.gen f (make (.atom x) True.intro)
    have y : Deriv (k+1) Γ (.lam (guardTerm (.var 0) t)) poly := by
      simpa only [value,Ty.close,if_true,poly] using g
    exact ⟨_,.app (offerAt c e clBottom) y⟩

theorem buildTest (c : ContextOK k Γ o) (e : Has k Γ i v) (h : Closed a)
    (ok : Pass k (param v a::Γ) t) :
    Pass k Γ (.app (gate k (read k o i) (testFn t)) ident) := by
  have f := buildFn c (clParam v h) ok
  exact ⟨_,.app (share (by have := c.high; omega) _ c.clean (offerAt c e h) f) (identParam _ h)⟩

theorem acceptCall (pos : 2 ≤ k+1) (e : Γ[i]? = some (param v a))
    (d : Deriv (k+1) Γ t a) (h : Closed a) :
    Deriv (k+1) Γ (.app (.var i) t) a := by
  cases v with
  | true => exact .app (.var e) d
  | false => exact .app (openPoly (.var e) pos h) d

theorem buildProbe (c : ContextOK k Γ o) (e : Has k Γ i v)
    (u : Deriv (k+1) Γ t a) : Pass k Γ (probe k o i t) := by
  have h := u.closed c.clean
  exact buildTest c e h ⟨_,acceptCall (v := v) (by have := c.high; omega) rfl (u.shift c.clean) h⟩

theorem buildChecks (c : ContextOK k Γ o) (e : Has k Γ i v) :
    Wants (k+1) Γ (checks k o i) := by
  have pos := c.high
  have u : Deriv (k+1) Γ (.var i) (box k v) := .var e
  have l := u.discard c.clean
  unfold Wants checks
  refine List.forall_mem_cons.mpr ⟨buildOuter c e ?_,List.forall_mem_cons.mpr
    ⟨buildProbe c e u, List.forall_mem_cons.mpr ⟨buildProbe c e l,by simp⟩⟩⟩
  intro a h
  exact ⟨_,acceptCall (v := v) (by omega) rfl (anyType (ctxNext c (clParam v h)) h) h⟩

end FrontierResearch.Copies
