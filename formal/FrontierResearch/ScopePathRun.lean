import FrontierResearch.ScopePathMark
import FrontierResearch.JointSupplyShortList

namespace FrontierResearch.ScopePath
open Ty Term Only Relay Switch Overlay Hide Crossing Shell

def receiver (r : Nat) (t : Term) :=
  Term.lam (hold r (Hide.body 0 (payload t) dummy))

theorem makerShift (s k : Nat) : (maker s k).shift = maker s k := by
  rw [maker,shift,ren,JointSupply.Short.holdRen,loopBody,ren,trailRen]
  rfl

theorem receiverShift (r : Nat) (t : Term) : (receiver r t).shift = receiver r t := by
  rw [receiver,shift,ren,JointSupply.Short.holdRen,Hide.body,trail,ren,ren,ren,ren,ren,
    (payloadForm t).1.keepRen (by simp)]
  rfl

theorem runIds (k : Nat) (w : Run t u) : Run (trail k t) (trail k u) := by
  induction k generalizing t u with
  | zero => exact w
  | succ _ ih => exact ih w.fn

theorem dropIds (k : Nat) (t : Term) : Run (trail k (hold k t)) t := by
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    have h := Beta.root (b := (hold k t).shift) (u := ident)
    rw [eraseArgument] at h
    exact (runIds k (.one h)).trans ih

def marker := Term.lam (.app (.var 1) (.var 0))

theorem exposeMarker (s k : Nat) :
    Run (trail k (.app (maker s k).shift (tag s))) marker := by
  rw [makerShift]
  have h := Beta.root (b := hold k (loopBody s)) (u := tag s)
  rw [JointSupply.Short.holdSub] at h
  apply ((runIds k (.one h)).trans (dropIds k _)).trans
  rw [loopBody,subst,trailSub]
  apply Run.lam
  change Run (trail s (.app (tag s).shift (.var 0))) (.app (.var 1) (.var 0))
  have e := Beta.root (b := (Term.app (first s) (.app (.var 1) (.var 0))).ren
    (liftIndex Nat.succ)) (u := .var 0)
  rw [ren,firstRen,subst] at e
  have z := eraseArgument (first s) (.var 0)
  rw [shift,firstRen] at z
  rw [z] at e
  rw [tag,shift,ren,ren,firstRen]
  exact (runIds s (.one e)).trans (deliver s _)

theorem receive (r : Nat) (t : Term) :
    Run (.app (receiver r t).shift marker) (hold r (Hide.body 0 (payload t) dummy)) := by
  rw [receiverShift]
  have h := Beta.root (b := hold r (Hide.body 0 (payload t) dummy)) (u := marker)
  rw [JointSupply.Short.holdSub,Hide.body,trail,subst,subst,subst,subst,subst,
    (payloadForm t).1.keepSub (by simp)] at h
  apply (Run.one h).trans
  have e (u : Term) : Run (.app marker u) (.app (.var 0) u) := .one .root
  have w := ((e dummy).fn (v := ident)).fn (v := .app marker (payload t))
  have q : Run (.app (.app (.app marker dummy) ident) (.app marker (payload t)))
      (Hide.body 0 (payload t) dummy) := w.trans (e _).arg
  clear h
  induction r with
  | zero => exact q
  | succ _ ih => exact ih.shifted.lam

/-- Exchange the two calls while v is monomorphic. Only then supply I. -/
theorem extract (pos : 2 ≤ n) (c : Ready n Γ) (cl : Closed a) (m : Trim n a)
    (d : Deriv n (diag a::Γ) (Hide.body 0 (payload t) dummy) r) :
    Typable n t := by
  have w : Exchange (Hide.body 0 (payload t) dummy) (Hide.body 0 dummy (payload t)) :=
    .both (.left .atCall) .atCall
  have cp := c.cons (a := diag a) ⟨cl,cl⟩ ⟨m,m⟩
  have y := w.keep d cp.clean (a := diag a) rfl True.intro
  have p : Deriv n Γ ident (diag a) := .lam cl (.var rfl)
  have z : Typable n ((Hide.body 0 dummy (payload t)).subst (single ident)) :=
    ⟨_,_,c.clean,y.plug p c.clean⟩
  rw [Hide.body,trail,subst,subst,subst,(payloadForm t).1.keepSub (by simp)] at z
  exact unpack (by omega) (z.function.step (.fn .root))

theorem transferBack (pos : 2 ≤ n) (lo : n ≤ s+1) (h : Mark s u b v)
    (w : Run v (Hide.body 0 (payload t) dummy))
    (z : Typable n (.app (.lam b) u)) : Typable n t := by
  obtain ⟨Γ,_,cl,d⟩ := z
  obtain ⟨_,p⟩ := normalize d cl
  have c := ready n cl
  obtain ⟨_,_,_,_,core,_⟩ := p.decompose
  cases core with
  | app f r =>
    obtain ⟨_,e⟩ := bodyAt f
    have mt := e.trim (c.cons (r.forget.closed c.clean) (r.trim c.trim)).trim
    obtain ⟨a,ca,ma,_,y⟩ := mark lo c h r e
    have cp := c.cons (a := diag a) ⟨ca,ca⟩ ⟨ma,ma⟩
    exact extract pos c ca ma (Overlay.run cp mt y w)

end FrontierResearch.ScopePath
