import FrontierResearch.DistributeExact
import FrontierResearch.ComputedExact
import FrontierResearch.BlotTest

namespace FrontierResearch.Padding
open Term Ty Hide Switch Only Distribute

/-- Even at zero the identity can be discarded in any context. -/
theorem remove (n : Nat) (t : Term) : SameAt n (.app t.discard ident) t := by
  have left : Converts n (.app t.discard ident) t := by
    intro Γ a q h _
    have b := Beta.root (b := t.shift) (u := ident)
    rw [eraseArgument] at b
    exact ⟨_,h.forget,.one b⟩
  have right : Converts n t (.app t.discard ident) := by
    intro Γ a q h c
    have v : Deriv n Γ ident polyId := weakenClosed (identityType n)
    exact ⟨_,.app (.lam (v.closed c) (h.forget.shift c)) v,.refl _⟩
  exact fun c => ⟨left.use c,right.use c⟩

def useTwice (k : Nat) (t p : Term) :=
  Term.app (.app (trail k (.app p dummy.discard)) ident) (.app p (payload t).discard)

def body (k : Nat) (t : Term) := useTwice k t (.app (.var 0) ident)

def program (k : Nat) (t : Term) :=
  Term.app (.lam (body k t)) (Computed.supplier k).discard

theorem congr (h : SameAt n f g) (k : Nat) (t : Term) :
    SameAt n (useTwice k t f) (useTwice k t g) := by
  have extend {a b : Term} (r : SameAt n a b) : SameAt n (trail k a) (trail k b) := by
    induction k generalizing a b with
    | zero => exact r
    | succ _ ih => exact ih (r.app (SameAt.refl _))
  exact ((extend (h.app (SameAt.refl _))).app (SameAt.refl _)).app (h.app (SameAt.refl _))

theorem intact (c : Scoped i t) : ReplaceCalls f g i t t := by
  induction t generalizing i with
  | var => exact .var (Nat.ne_of_lt c)
  | lam _ ih => exact .lam (ih c)
  | app _ _ l r => exact .app (l c.1) (r c.2)

theorem saved (t : Term) : Scoped 0 (payload t).discard := (payloadForm t).1.ren (by simp)

theorem spread (k : Nat) (t : Term) :
    Spread (body k t) (useTwice k t (.app (delayed 0) ident)) := by
  have i : Scoped 0 ident := Nat.zero_lt_one
  have extend {a b : Term} (r : Spread a b) : Spread (trail k a) (trail k b) := by
    induction k generalizing a b with
    | zero => exact r
    | succ _ ih => exact ih (.app r (intact i))
  have called : Spread (.app (.var 0) ident) (.app (delayed 0) ident) := .call (intact i)
  have d : Scoped 0 dummy.discard := Nat.zero_lt_succ _
  exact .app (.app (extend (.app called (intact d))) (intact i)) (.app called (intact (saved t)))

/-- Move the unused binder to the two calls and discharge both
identities. The rest of the supplier stays shared throughout. -/
theorem unpad (pos : 2 ≤ n) (k : Nat) (t : Term) :
    SameAt n (program k t) (Computed.program k t) :=
  (distribute pos (spread k t) (Computed.supplier k)).trans
    ((congr (remove n (.var 0)) k t).lam.app (SameAt.refl _))

theorem spectrum (pos : 2 ≤ n) (hk : 1 ≤ k) (t : Term) :
    Typable n (program k t) ↔ Typable n t ∨ k+2 ≤ n :=
  (unpad pos k t .hole).trans (Computed.spectrum pos hk t)

end FrontierResearch.Padding
