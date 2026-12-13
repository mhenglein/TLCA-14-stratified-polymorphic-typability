import FrontierResearch.RelayRun
import FrontierResearch.Silent
import FrontierResearch.Slots

namespace FrontierResearch.Hide
open Term Ty Relay

def closeSlots (t : Term) := wrap (slots t) t

theorem scopedIff (t : Term) : Scoped k t ↔ slots t ≤ k := by
  induction t generalizing k with
  | var => simp [Scoped,slots]; omega
  | lam _ ih => rw [Scoped,slots,ih]; omega
  | app _ _ f g => simp [Scoped,slots,f,g]; omega

theorem sealScoped (t : Term) : Scoped 0 (closeSlots t) := by
  suffices ∀ k d, slots t ≤ d+k → Scoped d (wrap k t) from this _ _ (by simp)
  intro k
  induction k with
  | zero => exact fun _ z => (scopedIff _).mpr z
  | succ _ ih => exact fun d z => ih (d+1) (by omega)

theorem sealIff (pos : 1 ≤ n) (t : Term) : Typable n (closeSlots t) ↔ Typable n t := by
  unfold closeSlots
  generalize slots t = k
  induction k with
  | zero => exact Iff.rfl
  | succ _ ih => exact (abstractBody pos).trans ih

/-- Insert one use of a designated variable ahead of every operator.
The input of interest has no free slots. -/
def splitAtVar (i : Nat) : Term → Term
  | .var x => .var x
  | .lam u => .lam (splitAtVar (i+1) u)
  | .app f u => .app (.app (.var i) (splitAtVar i f)) (splitAtVar i u)

theorem splitForm (s : Scoped i t) :
    Normal (i+1) (splitAtVar i t) ∧ Final (splitAtVar i t) ∧ Scoped (i+1) (splitAtVar i t) := by
  induction t generalizing i with
  | var x =>
    have lt := Nat.lt_succ_of_lt (show x < i from s)
    exact ⟨.head (.var lt),.var,lt⟩
  | lam _ ih =>
    obtain ⟨m,f,c⟩ := ih (i := i+1) s
    exact ⟨.lam m,f.lam,c⟩
  | app _ _ l r =>
    obtain ⟨m,f,c⟩ := l s.1
    obtain ⟨q,g,d⟩ := r s.2
    exact ⟨.head (.app (.app (.var (Nat.lt_succ_self i)) m) q),
      (Final.var.app f rfl).app g rfl,⟨Nat.lt_succ_self _,c⟩,d⟩

theorem undoSplit (s : Scoped i t) (e : σ i = ident)
    (a : ∀ j, j < i → σ j = .var j) : Run ((splitAtVar i t).subst σ) t := by
  induction t generalizing i σ with
  | var x => rw [splitAtVar,subst,a x s]; exact .refl _
  | lam _ ih =>
    apply Run.lam
    apply ih (i := i+1) (σ := liftTerms σ) s
    · rw [liftTerms,e]; rfl
    intro j z
    cases j with
    | zero => rfl
    | succ j => rw [liftTerms,a j (by omega)]; rfl
  | app f u l r =>
    rw [splitAtVar,subst,subst,subst,e]
    have step : Run (.app ident ((splitAtVar i f).subst σ)) _ :=
      Run.one (Beta.root (b := .var 0) (u := ((splitAtVar i f).subst σ)))
    exact (step.trans (l s.1 e a)).fn.trans (r s.2 e a).arg

def polyId := Ty.all (.arr (.ref 0) (.ref 0))
def answer := Ty.arr bottom bottom
def port := Ty.arr polyId (waitFor 1 answer)

/-- The sole repeated hypothesis is the ordinary identity scheme. -/
theorem splitType (pos : 2 ≤ n) (d : Deriv n Γ t a)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some polyId) :
    Deriv n Γ (splitAtVar i t) a := by
  induction d generalizing i with
  | var y => exact .var y
  | lam b _ ih =>
    exact .lam b (ih (by simp [Clean,b]; exact c) (i := i+1) e)
  | app f _ l r =>
    have m : Deriv n _ (.var i) polyId := .var e
    exact .app (.app (.inst (b := .arr (.ref 0) (.ref 0)) m pos (f.closed c)) (l c e)) (r c e)
  | gen f _ ih => exact .gen f (ih c e)
  | inst _ z b ih => exact .inst (ih c e) z b

/-- The two lambdas after the marker make the result type independent
of the source. The outer one will receive the passive argument. -/
def payload (t : Term) : Term :=
  .lam (.lam (.lam (.app (.var 0) (splitAtVar 2 (closeSlots t)))))

def dummy : Term := .lam (.lam ident)

theorem sealedAt (t : Term) (d : Nat) : Scoped d (closeSlots t) :=
  (scopedIff _).mpr (Nat.le_trans ((scopedIff _).mp (sealScoped t)) (Nat.zero_le _))

theorem payloadForm (t : Term) :
    Scoped 0 (payload t) ∧ Final (payload t) ∧ Typable 1 (payload t) := by
  obtain ⟨q,f,c⟩ := splitForm (sealedAt t 2)
  exact ⟨⟨Nat.zero_lt_succ _,c⟩,(Final.var.app f rfl).lam.lam.lam,
    normalOne (k := 0) (.lam (.lam (.lam (.head (.app (.var (by decide)) q)))))⟩

theorem unpack (pos : 1 ≤ n) (h : Typable n (.app (payload t) ident)) : Typable n t := by
  have q := (h.step .root).body.body.argument
  have p := undoSplit (sealedAt t 2) (σ := liftTerms (liftTerms (single ident))) rfl
    (fun j z => by match j with | 0 | 1 => rfl | _+2 => omega)
  exact (sealIff pos _).mp (q.steps p.choose_spec)

theorem payloadType (pos : 2 ≤ n) (ok : Typable n t) : Deriv n [] (payload t) port := by
  obtain ⟨Γ,a,_,d⟩ := (sealIff (by omega) t).mpr ok
  have e : Deriv n [] (closeSlots t) a := by
    simpa using cutEnv d (k := 0) ((scopedIff _).mp (sealScoped t))
  let Δ := [bottom,Ty.atom 0,polyId]
  have c : Clean (.scope 0) Δ := by simp [Clean,Δ,bottom,polyId,Ty.ok,Guard.down,Guard.refOK,Guard.atomOK]
  have d' : Deriv n Δ (closeSlots t) a := by
    have q := e.move (Δ := Δ) (ρ := id) (by simp [Clean]) (by simp)
    rwa [renId] at q
  have f := fromLeaf (show Deriv n Δ (.var 0) bottom from .var rfl) (by omega)
    (a := .arr a bottom) ⟨d'.closed c,Nat.zero_lt_one⟩
  have b := Deriv.app f (splitType pos d' c (i := 2) rfl)
  have fresh : Clean (.fresh 0) [polyId] := by simp [Clean,polyId,Ty.ok,Guard.down,Guard.refOK]
  have r := Deriv.lam (a := bottom) Nat.zero_lt_one b
  exact .lam (a := polyId) ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩ (.gen fresh (.lam (a := .atom 0) True.intro r))

end FrontierResearch.Hide
