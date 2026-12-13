import FrontierResearch.BindingLimit
import FrontierResearch.HiddenExact

namespace FrontierResearch.Word
open Term Ty Binding

/-- Slot zero receives the last argument. -/
def give : Nat → Term → (Nat → Term) → Term
  | 0, f, _ => f
  | r+1, f, u => give r (.app f (u r)) u

def fill : Nat → Term → (Nat → Term) → Term
  | 0, f, _ => f
  | r+1, f, u => fill r (f.subst (under r (single (u r)))) u

theorem giveStep (d : Nat) (b : Beta s p t) : ∃ q, Beta (give d s u) q (give d t u) := by
  induction d generalizing s p t with
  | zero => exact ⟨_,b⟩
  | succ d ih => exact ih (.fn b)

theorem runBlock (r : Nat) (t : Term) (u : Nat → Term) :
    Steps r (give r (wrap r t) u) (fill r t u) := by
  induction r generalizing t with
  | zero => exact .nil
  | succ r ih =>
    have b := Beta.root (b := wrap r t) (u := u r)
    rw [wrapSub] at b
    obtain ⟨_,s⟩ := giveStep (u := u) r b
    exact .cons s (ih _)

theorem giveMap (φ : Term → Term)
    (law : ∀ f x, φ (.app f x) = .app (φ f) (φ x)) (d : Nat) (f : Term) (u : Nat → Term) :
    φ (give d f u) = give d (φ f) (φ ∘ u) := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => rw [give,ih,law]; rfl

theorem giveExt (d : Nat) (f : Term) (e : ∀ i, i < d → u i = v i) :
    give d f u = give d f v := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [give,give,e d (by omega)]
    exact ih _ fun i h => e i (by omega)

theorem fillApp (u : Nat → Term) (r : Nat) (f x : Term) :
    fill r (.app f x) u = .app (fill r f u) (fill r x u) := by
  induction r generalizing f x with
  | zero => rfl
  | succ r ih => rw [fill,subst,ih]; rfl

theorem fillClosed (r : Nat) (u : Nat → Term) (c : Scoped 0 t) : fill r t u = t := by
  induction r with
  | zero => rfl
  | succ r ih => rw [fill,c.keepSub (by simp),ih]

theorem fillSlot (lt : i < r) (c : Scoped 0 (u i)) : fill r (.var i) u = u i := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [fill,subst]
    by_cases e : i = r
    · subst i
      rw [atSlot _ c,fillClosed _ _ c]
    · rw [below (show i < r by omega),ih (by omega)]

def arrow : Nat → (Nat → Ty) → Ty → Ty
  | 0, _, b => b
  | r+1, a, b => .arr (a r) (arrow r a b)

def env (r : Nat) (a : Nat → Ty) (Γ : List Ty) := (List.range r).map a ++ Γ

theorem lookup (lt : i < r) : (env r a Γ)[i]? = some (a i) := by
  simp [env,List.getElem?_append_left,lt]

theorem closedArrow (ca : ∀ i, i < r → Closed (a i)) (cb : Closed b) :
    Closed (arrow r a b) := by
  induction r with
  | zero => exact cb
  | succ r ih => exact ⟨ca r (by omega),ih fun i h => ca i (by omega)⟩

theorem abstractAll (ca : ∀ i, i < r → Closed (a i)) (d : Deriv n (env r a Γ) t b) :
    Deriv n Γ (wrap r t) (arrow r a b) := by
  induction r generalizing Γ with
  | zero => simpa [env,wrap,arrow] using d
  | succ r ih =>
    apply Deriv.lam (ca r (by omega))
    apply ih (fun i h => ca i (by omega))
    simpa [env,List.range_succ] using d

theorem supply (d : Deriv n Γ f (arrow r a b)) (p : ∀ i, i < r → Deriv n Γ (u i) (a i)) :
    Deriv n Γ (give r f u) b := by
  induction r generalizing f with
  | zero => exact d
  | succ r ih => exact ih (.app d (p r (by omega))) fun i h => p i (by omega)

end FrontierResearch.Word
