import FrontierResearch.CrossingFamily
import FrontierResearch.OverlayPaths

namespace FrontierResearch.Crossing
open Term Ty Only Relay Switch Overlay Buried

/-- Only a missing occurrence needs an extra check. -/
def ensure (b t u : Term) := if uses 0 b = 0 then guardTerm t u else t

def branch (k : Nat) (b u : Term) :=
  ensure b (copies k b u) (.app (.var 0) u.shift)

def localResult (b u : Term) := ensure b (b.subst (single u)) u

theorem ensureKeeps (c : Clean (.scope 0) Γ) (d : Deriv n Γ t a)
    (p : Deriv n Γ u q) : Deriv n Γ (ensure b t u) a := by
  unfold ensure
  split
  · exact Overlay.keep c d p
  · exact d

theorem traceUse (b : Term) (h : uses i b ≠ 0) (σ : Nat → Term) :
    Overlap.Find (σ i) (b.subst σ) := by
  induction b generalizing i σ with
  | var j =>
    by_cases eq : i = j
    · subst j; exact .here
    · simp [uses,eq] at h
  | lam b ih => exact .under (ih h (liftTerms σ))
  | app f v l r =>
    by_cases x : uses i f = 0
    · rw [uses,x,Nat.zero_add] at h
      exact .arg (r h σ)
    · exact .fn (l x σ)

/-- Retain the argument even if b ignores it. -/
theorem ensureReads (c : Ready n Γ) (m : Trim n a)
    (d : Deriv n Γ (ensure b (b.subst σ) u) a) (f : Overlap.Find u (σ 0)) :
    Deriv n Γ (b.subst σ) a ∧ ∃ r, Deriv n Γ u r := by
  unfold ensure at d
  split at d
  · exact (guardIff c m).mp d
  · rename_i h
    obtain ⟨_,z⟩ := again c m d
    obtain ⟨_,_,v⟩ := Overlap.seen (traceUse b h σ) z
    obtain ⟨_,_,w⟩ := Overlap.seen f v
    exact ⟨d,_,w.forget⟩

theorem findTrail (s : Nat) (h : Overlap.Find v t) :
    Overlap.Find v (trail s t) := by
  induction s generalizing t with
  | zero => exact h
  | succ _ ih => exact ih (.fn h)

theorem inside (c : Ready n (p::Γ)) (m : Trim n a)
    (d : Deriv n (p::Γ) (branch k b u) a) :
    Deriv n (p::Γ) (copies k b u) a ∧ ∃ r, Deriv n (p::Γ) (.app (.var 0) u.shift) r :=
  ensureReads (σ := Relay.keep (send k u)) c m d (findTrail k .here)

theorem localIff (c : Ready n Γ) (m : Trim n a) :
    Deriv n Γ (localResult b u) a ↔
      Deriv n Γ (b.subst (single u)) a ∧ ∃ r, Deriv n Γ u r := by
  exact ⟨fun d => ensureReads (σ := single u) c m d .here,
    fun ⟨x,_,y⟩ => ensureKeeps c.clean x y⟩

/-- Transport the whole body into a context with the original binder.
No argument type is chosen independently at different occurrences. -/
theorem recover (c : Ready n Γ) (m : Trim n a) (w : Deriv n Γ (first k) p)
    (mp : Trim n p) (l : Locked n p)
    (d : Deriv n (p::Γ) (branch k b u) a) :
    Deriv n Γ u p.input ∧ Deriv n (p.input::Γ) b a := by
  have cp := c.cons (w.closed c.clean) mp
  obtain ⟨x,_,y⟩ := inside cp m d
  have h := (slot cp rfl l y).1.plug w c.clean
  rw [eraseArgument] at h
  have cq := c.cons (h.closed c.clean) (trimInput mp)
  have proj := w.shift (b := p.input) c.clean
  rw [shift,firstRen] at proj
  have v := (changeCopies k b u).replay x cp.clean rfl l (Δ := p.input::Γ) rfl
    (by intro i ne; cases i with
        | zero => contradiction
        | succ => rfl) cq.clean proj
  exact ⟨h,run cq m v (Relay.restore k b)⟩

theorem sendBody (pos : 2 ≤ n) (k : Nat) (c : Clean (.scope 0) Γ)
    (d : Deriv n Γ u p) (h : Deriv n (p::Γ) b a) :
    Deriv n (.arr p (waitFor k p)::Γ) (branch k b u) a := by
  have cl := d.closed c
  have cp := List.forall_mem_cons.mpr ⟨(monoFirst (n := n) k c cl).closed c,c⟩
  have x : Deriv n (.arr p (waitFor k p)::Γ) (.var 0) (.arr p (waitFor k p)) := .var rfl
  have check := Deriv.app x (d.shift c)
  have fed : Deriv n (.arr p (waitFor k p)::Γ) (send k u) p := trailType pos k cl check
  have v := h.fill (τ := Relay.keep (send k u)) cp (properAtom (n := n)) (by
    intro i t e
    rw [subId]
    cases i with
    | zero => obtain rfl : p = t := Option.some.inj e; exact fed
    | succ j => exact .var e)
  rw [subId] at v
  exact ensureKeeps cp v check

theorem discharge (c : Ready n Γ) (m : Trim n a) (w : Deriv n Γ (first k) p)
    (mp : Trim n p) (d : Deriv n (p::Γ) (branch k b u) a) :
    Deriv n Γ (localResult b u) a := by
  obtain ⟨x,_,y⟩ := inside (c.cons (w.closed c.clean) mp) m d
  obtain ⟨_,_,_,q⟩ := appParts y
  have h := q.plug w c.clean
  rw [eraseArgument] at h
  exact ensureKeeps c.clean (run c m (x.plug w c.clean) (runCopies k b u)) h

theorem sendLocal (hi : k+2 ≤ n) (c : Ready n Γ) (m : Trim n a)
    (d : Deriv n Γ (localResult b u) a) :
    Deriv n (selector k::Γ) (branch k b u) a := by
  obtain ⟨x,_,y⟩ := (localIff c m).mp d
  have cp := List.forall_mem_cons.mpr ⟨selectorClosed k,c.clean⟩
  have p : Deriv n (selector k::Γ) (.var 0) (selector k) := .var rfl
  exact ensureKeeps cp ((insertCopies k b u).replay (x.shift c.clean) cp rfl hi)
    (.app (startCall p hi (y.closed c.clean)) (y.shift c.clean))

end FrontierResearch.Crossing
