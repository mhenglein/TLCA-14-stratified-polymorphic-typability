import FrontierResearch.DistributeExact

namespace FrontierResearch.Distribute
open Term Shape Only Relay

/-- Under the binders for p, x and f, use x and x I as the two inputs. -/
def two (p : Term) :=
  Term.app (.app p (.var 1)) (.app p (.app (.var 1) ident))

def frame : Context := .lam (.fn (.lam .hole) ident)

def before := frame.fill (.app (.lam (two (.var 0))) (Term.var 1).discard)
def after := frame.fill (.app (.lam (two (delayed 0))) (.var 1))

theorem changed : Spread (two (.var 0)) (two (delayed 0)) :=
  .app (.call (.var (by decide))) (.call (.app (.var (by decide)) (.lam (.var (by decide)))))

theorem low : Typable 1 after := by
  let a := Shape.fork .leaf .leaf
  let b := Shape.fork a a
  have first : Simple 1 [leaf,b,leaf] (.app (delayed 0) (.var 1)) a :=
    .app (.lam (a := b) (.grow rfl (.var (i := 1) rfl))) (.var rfl)
  have second : Simple 1 [leaf,b,leaf] (.app (delayed 0) (.app (.var 1) ident)) leaf :=
    .app (.lam (a := a) (.var rfl)) (.app (.var (a := b) rfl) (.lam (.var rfl)))
  have both := Simple.app first second
  apply (lowOrders (Nat.le_refl 1)).mpr
  exact ⟨[],fork leaf leaf,.lam (.app (.lam (.app (.lam both) (.var rfl))) (.lam (.var rfl)))⟩

theorem fixed (e : Γ[i]? = some (Shape.fork a b)) (h : Simple n Γ (.var i) c) :
    c = .fork a b := by
  generalize eq : Term.var i = t at h
  induction h with
  | var u => cases eq; rw [e] at u; exact (Option.some.inj u).symm
  | lam | app => cases eq
  | grow _ _ ih => cases ih e eq

theorem result (e : Γ[i]? = some (Shape.fork a b))
    (h : Simple n Γ (.app (.var i) t) c) : c = b ∨ b = .leaf := by
  generalize eq : Term.app (.var i) t = s at h
  induction h with
  | var | lam => cases eq
  | app f _ => cases eq; exact .inl (Shape.fork.inj (fixed e f)).2
  | grow _ _ ih => exact .inr ((ih e eq).elim Eq.symm id)

theorem high (le : n ≤ 1) : ¬ Typable n before := by
  intro d
  obtain ⟨Γ,_,w⟩ := (lowOrders le).mp d
  obtain ⟨_,_,_,v⟩ := lamInv w
  obtain ⟨_,_,f,x⟩ := appInv v
  obtain ⟨a,b,rfl,hx⟩ := lamInv x
  obtain ⟨_,_,e,t⟩ := lamInv f
  cases e
  obtain ⟨_,_,g,s⟩ := appInv t
  obtain ⟨u,v,rfl,_⟩ := lamInv s
  obtain ⟨_,_,e,t⟩ := lamInv g
  cases e
  obtain ⟨_,_,l,r⟩ := appInv t
  obtain ⟨_,_,p,q⟩ := appInv l
  obtain ⟨_,_,p',q'⟩ := appInv r
  cases rigid p
  cases rigid p'
  have same := fixed (a := a) (b := b) (by rfl) q
  rcases result (a := a) (b := b) (by rfl) q' with eq | eq
  · rw [eq] at same
    have k := congrArg sizeOf same
    simp at k
  · obtain ⟨_,_,g',j⟩ := appInv q'
    obtain ⟨_,_,rfl,_⟩ := lamInv j
    cases fixed (a := a) (b := b) (by rfl) g'
    subst b
    cases rigid hx

theorem boundary :
    ¬ Typable 1 before ∧ Typable 1 after ∧ Typable 2 before := by
  exact ⟨high (Nat.le_refl _),low,
    (distribute (Nat.le_refl 2) changed (.var 1) frame).mpr (monotone (by decide) low)⟩

/-- Distinct local binders and a call nested inside an argument. -/
theorem nested :
    Spread (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
      (.lam (.app (delayed 1) (.app (delayed 1) (.var 0)))) :=
  .lam (.call (.call (.var (by decide))))

end FrontierResearch.Distribute
