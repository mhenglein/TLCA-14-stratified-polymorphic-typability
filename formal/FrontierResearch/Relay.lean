import FrontierResearch.Switch

namespace FrontierResearch.Relay
open Term Ty Switch

/-- Replace slot zero without removing its binder. -/
def keep (a : Term) : Nat → Term
  | 0 => a
  | i+1 => .var (i+1)

def send (k : Nat) (u : Term) := trail k (.app (.var 0) u.shift)
def copies (k : Nat) (b u : Term) := b.subst (keep (send k u))

/-- The ignored argument checks u even if b does not use its parameter. -/
def pass (k : Nat) (b u : Term) :=
  Term.app (.lam (.app (copies k b u).discard (.app (.var 0) u.shift))) (first k)

/-- The ordinary contractum with the input retained once for erasure. -/
def retain (b u : Term) := Term.app (b.subst (single u)).discard u

def returned (k : Nat) (b : Term) :=
  b.subst (keep (trail k (.app (first k) (.var 0))))

/-- Redirect every use of the projection parameter p to the actual
projection. At a selected call p U replace the whole input by x, the
new parameter at the same position i. -/
inductive Change (k : Nat) : Nat → Term → Term → Prop where
  | same : j ≠ i → Change k i (.var j) (.var j)
  | supply : Change k i (.var i) (first k)
  | use : Change k i (.app (.var i) u) (.app (first k) (.var i))
  | lam : Change k (i+1) t v → Change k i (.lam t) (.lam v)
  | app : Change k i t v → Change k i a b → Change k i (.app t a) (.app v b)

theorem Change.rename (p : Change k i t u) (inj : Function.Injective ρ) :
    Change k (ρ i) (t.ren ρ) (u.ren ρ) := by
  induction p generalizing ρ with
  | same e => exact .same (fun h => e (inj h))
  | supply => rw [firstRen]; exact .supply
  | use => simp only [ren,firstRen]; exact .use
  | lam _ ih =>
    apply Change.lam
    apply ih (ρ := liftIndex ρ)
    intro i j e
    cases i <;> cases j <;> simp [liftIndex] at *
    exact inj e
  | app _ _ l r => exact .app (l inj) (r inj)

theorem Change.applySub (t : Term) (p : ∀ j, Change k i (σ j) (τ j)) :
    Change k i (t.subst σ) (t.subst τ) := by
  induction t generalizing σ τ i with
  | var j => exact p j
  | app _ _ l r => exact .app (l p) (r p)
  | lam _ ih =>
    apply Change.lam
    apply ih (σ := liftTerms σ) (τ := liftTerms τ)
    intro j
    cases j with
    | zero => exact .same (Nat.succ_ne_zero _).symm
    | succ j => exact (p j).rename (fun _ _ => Nat.succ.inj)

theorem Change.trail (p : Change k i t u) (j : Nat) :
    Change k i (Switch.trail j t) (Switch.trail j u) := by
  induction j generalizing t u with
  | zero => exact p
  | succ _ ih => exact ih (.app p (.lam (.same (Nat.succ_ne_zero _).symm)))

theorem changeCopies (k : Nat) (b u : Term) : Change k 0 (copies k b u) (returned k b) := by
  apply Change.applySub
  intro j
  cases j with
  | zero => exact Change.use.trail k
  | succ _ => exact .same (Nat.succ_ne_zero _)

theorem inputFresh {a : Ty} (h : a.ok (.fresh x)) : a.input.ok (.fresh x) := by
  induction a with
  | atom | ref => exact h
  | arr => exact h.1
  | all _ ih => exact ih h

theorem cleanInput {Γ Δ : List Ty} {i : Nat} {a : Ty} (h : Clean (.fresh x) Γ) (e : Γ[i]? = some a)
    (r : Δ[i]? = some a.input) (f : ∀ j, j ≠ i → Δ[j]? = Γ[j]?) : Clean (.fresh x) Δ := by
  intro z hz
  obtain ⟨j,g⟩ := List.mem_iff_getElem?.mp hz
  by_cases d : j = i
  · subst j
    rw [r] at g
    cases g
    exact inputFresh (h a (List.mem_of_getElem? e))
  · rw [f j d] at g
    exact h z (List.mem_of_getElem? g)

/-- Replaying the proof changes one slot, even below intervening binders.
The new domain introduces no atom that was fresh for the projection. -/
theorem Change.replay (s : Change k i t v) (d : Deriv n Γ t b) (c : Clean (.scope 0) Γ)
    (e : Γ[i]? = some a) (l : Locked n a) (r : Δ[i]? = some a.input)
    (f : ∀ j, j ≠ i → Δ[j]? = Γ[j]?) (g : Clean (.scope 0) Δ)
    (p : Deriv n Δ (first k) a) : Deriv n Δ v b := by
  induction d generalizing i v Δ with
  | var w =>
    cases s with
    | same ne => exact .var ((f _ ne).trans w)
    | supply => rw [e] at w; cases w; exact p
  | @lam t _ _ _ cl _ ih =>
    cases s with
    | lam w =>
      have x := p.shift (b := t) g
      rw [shift,firstRen] at x
      refine .lam cl (ih w (by simp [Clean,cl]; exact c) e r ?_
        (by simp [Clean,cl]; exact g) x)
      intro j ne
      cases j with
      | zero => rfl
      | succ j => exact f j (fun z => ne (congrArg Nat.succ z))
  | app d _ left right =>
    cases s with
    | app u w => exact .app (left u c e r f g p) (right w c e r f g p)
    | use =>
      have eq := sameInput d c e l
      refine .app (left .supply c e r f g p) (.var ?_)
      rw [r,← eq]
      rfl
  | gen fr _ ih => exact .gen (cleanInput fr e r f) (ih s c e r f g p)
  | inst _ cost cl ih => exact .inst (ih s c e r f g p) cost cl

/-- Insert a call at selected copies of the actual argument. -/
inductive Insert (k : Nat) : Nat → Term → Term → Prop where
  | var : Insert k i (.var j) (.var j)
  | copy : Insert k i u (trail k (.app (.var i) u))
  | lam : Insert k (i+1) t v → Insert k i (.lam t) (.lam v)
  | app : Insert k i t v → Insert k i a b → Insert k i (.app t a) (.app v b)

theorem trailRen (j : Nat) (t : Term) (ρ : Nat → Nat) :
    (trail j t).ren ρ = trail j (t.ren ρ) := by
  induction j generalizing t with
  | zero => rfl
  | succ j ih => rw [trail,trail,ih]; rfl

theorem Insert.rename (p : Insert k i t u) (ρ : Nat → Nat) :
    Insert k (ρ i) (t.ren ρ) (u.ren ρ) := by
  induction p generalizing ρ with
  | var => exact .var
  | copy => rw [trailRen]; exact .copy
  | lam _ ih => exact .lam (ih (liftIndex ρ))
  | app _ _ l r => exact .app (l ρ) (r ρ)

theorem Insert.applySub (t : Term) (p : ∀ j, Insert k i (σ j) (τ j)) :
    Insert k i (t.subst σ) (t.subst τ) := by
  induction t generalizing σ τ i with
  | var j => exact p j
  | app _ _ l r => exact .app (l p) (r p)
  | lam _ ih =>
    apply Insert.lam
    apply ih (σ := liftTerms σ) (τ := liftTerms τ)
    intro j
    cases j with
    | zero => exact .var
    | succ j => exact (p j).rename Nat.succ

theorem insertCopies (k : Nat) (b u : Term) :
    Insert k 0 (b.subst (single u)).shift (copies k b u) := by
  have e : b.ren id = b := renId b
  have r := renSub b (ρ := id) (σ := keep u.shift) (τ := single u) (π := Nat.succ)
    (fun j => by cases j <;> rfl)
  rw [e] at r
  rw [shift,← r]
  apply Insert.applySub
  intro j
  cases j with
  | zero => exact .copy
  | succ _ => exact .var

theorem insertOne (d : Deriv n Γ u a) (c : Clean (.scope 0) Γ)
    (e : Γ[i]? = some (selector k)) (hi : k+2 ≤ n) :
    Deriv n Γ (trail k (.app (.var i) u)) a := by
  have t := d.closed c
  exact trailType (by omega) k t (.app (startCall (.var e) hi t) d)

theorem Insert.replay (s : Insert k i t v) (d : Deriv n Γ t b)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some (selector k)) (hi : k+2 ≤ n) :
    Deriv n Γ v b := by
  induction d generalizing v i with
  | var w =>
    cases s with
    | var => exact .var w
    | copy => exact insertOne (.var w) c e hi
  | lam cl b ih =>
    cases s with
    | lam p => exact .lam cl (ih p (by simp [Clean,cl]; exact c) e)
    | copy => exact insertOne (.lam cl b) c e hi
  | app f x l r =>
    cases s with
    | app u v => exact .app (l u c e) (r v c e)
    | copy => exact insertOne (.app f x) c e hi
  | gen fr _ ih => exact .gen fr (ih s c e)
  | inst _ co cl ih => exact .inst (ih s c e) co cl

end FrontierResearch.Relay
