import FrontierResearch.HiddenExact

namespace FrontierResearch.Square
open Term Hide Silent

def applyI : Term := .lam (.lam (.app (.var 0) ident))

def triple (p z b : Term) : Term := .app (.app (.app p z) applyI) b

/-- λp u. u (λz. p z A B). The argument B is closed even for open t. -/
def body (t : Term) : Term :=
  .lam (.app (.var 0) (.lam (triple (.var 2) (.var 0) (payload t))))

def value (t : Term) := Term.lam (body t)

theorem closed (t : Term) : Scoped 0 (value t) := by
  have h : Scoped 3 (payload t) :=
    (scopedIff _).mpr (Nat.le_trans ((scopedIff _).mp (payloadForm t).1) (by decide))
  exact ⟨by simp [Scoped],⟨⟨by simp [Scoped],by simp [Scoped]⟩,
    by simp [Scoped,applyI,ident]⟩,h⟩

theorem normal (t : Term) : Final (body t) := by
  have a : Final applyI := (Final.var.app (.lam .var) rfl).lam.lam
  have b := ((Final.var (i := 2) |>.app (Final.var (i := 0)) rfl).app a rfl).app
    (payloadForm t).2.1 rfl
  exact (Final.var.app b.lam rfl).lam

theorem once (t : Term) : Uses 0 (body t) = [[.body,.arg,.body,.fn,.fn,.fn]] := by
  simp [body,triple,Uses,outsideEmpty (payloadForm t).1 (Nat.zero_le _),
    outsideEmpty (show Scoped 0 applyI from by simp [Scoped,applyI,ident]) (Nat.zero_le _)]

def stage (t : Term) : Term :=
  .lam (.app (.var 0) (.lam (triple (value t) (.var 0) (payload t))))

theorem first (t : Term) : OnlyRoot (.app (value t) (value t)) (stage t) := by
  suffices e : (body t).subst (single (value t)) = stage t by
    rw [← e]
    exact onlyBeta (normal t) (normal t).lam
  have f : (value t).shift = value t := (closed t).keepRen (by simp)
  have a : Scoped 0 applyI := by simp [Scoped,applyI,ident]
  simp only [body,triple,subst,liftTerms,single,f,
    (payloadForm t).1.keepSub (by simp),a.keepSub (by simp),stage]

/-- The call reached inside the two lambdas. -/
theorem force (t : Term) :
    Steps 4 (triple (value t) (.var 0) (payload t)) (.app (payload t) ident) := by
  refine .cons (.fn (.fn .root)) (.cons (.fn .root) (.cons (.fn .root) (.cons .root ?_)))
  exact .nil

theorem expose (t : Term) :
    Steps 5 (.app (value t) (value t))
      (.lam (.app (.var 0) (.lam (.app (payload t) ident)))) := by
  suffices ∀ {k u v}, Steps k u v →
      Steps k (.lam (.app (.var 0) (.lam u))) (.lam (.app (.var 0) (.lam v))) from
    .cons (first t).1 (this (force t))
  intro k u v h
  induction h with
  | nil => exact .nil
  | cons s _ ih => exact .cons (.body (.arg (.body s))) ih

theorem recover (pos : 1 ≤ n) (h : Typable n (.app (value t) (value t))) :
    Typable n t :=
  unpack pos (h.steps (expose t)).body.argument.body

end FrontierResearch.Square
