import FrontierResearch.WordCount

namespace FrontierResearch.Monadic
open Term

/-- Annotations are temporary values of set variables. -/
inductive Tree (α : Type) where
  | var (z : α) (i : Nat)
  | lam (z : α) (t : Tree α)
  | app (z : α) (f x : Tree α)

def Tree.term : Tree α → Term
  | .var _ i => .var i
  | .lam _ t => .lam t.term
  | .app _ f x => .app f.term x.term

def Tree.root : Tree α → α
  | .var z _ | .lam z _ | .app z _ _ => z

def dropBit : Tree (α × Bool) → Tree α
  | .var z i => .var z.1 i
  | .lam z t => .lam z.1 (dropBit t)
  | .app z f x => .app z.1 (dropBit f) (dropBit x)

theorem forget (t : Tree (α × Bool)) : (dropBit t).term = t.term := by
  induction t <;> simp_all [dropBit,Tree.term]

/-- A variable sees the mark at the other end of its exact binding
edge, or none if free. Even its raw index is available to the test. -/
inductive Neighbours (α : Type) where
  | var (i : Nat) (binder : Option α)
  | lam (body : α)
  | app (fn arg : α)

def occurs (p : α → Neighbours α → Prop) : List α → Tree α → Prop
  | env, .var z i => p z (.var i env[i]?)
  | env, .lam z t => p z (.lam t.root) ∨ occurs p (z :: env) t
  | env, .app z f x => p z (.app f.root x.root) ∨ occurs p env f ∨ occurs p env x

/-- Boolean operations and projection of an arbitrary subset of nodes.
A bit can be set at any collection of occurrences, including none. -/
inductive Query : {α : Type} → (Tree α → Prop) → Prop where
  | root (p : α → Prop) : Query (fun t => p t.root)
  | edge (p : α → Neighbours α → Prop) : Query (occurs p [])
  | neg {p : Tree α → Prop} : Query p → Query (fun t => ¬ p t)
  | both {p q : Tree α → Prop} : Query p → Query q → Query (fun t => p t ∧ q t)
  | choose {p : Tree (α × Bool) → Prop} :
      Query p → Query (fun t => ∃ u, dropBit u = t ∧ p u)

/-- Replace any number of marked closed regions with equal summaries.
The surrounding syntax may have free variables. -/
inductive Match (s : Tree α → β) : Tree α → Tree α → Prop where
  | same : Match s (.var z i) (.var z i)
  | lam : Match s t u → Match s (.lam z t) (.lam z u)
  | app : Match s f g → Match s x y → Match s (.app z f x) (.app z g y)
  | piece : Scoped 0 t.term → Scoped 0 u.term → s t = s u → Match s t u

theorem flip (m : Match s t u) : Match s u t := by
  induction m with
  | same => exact .same
  | lam _ ih => exact .lam ih
  | app _ _ ih jh => exact .app ih jh
  | piece ct cu e => exact .piece cu ct e.symm

theorem refineMatch {s : Tree α → β} {f : Tree α → γ}
    (h : ∀ x y, s x = s y → f x = f y) (m : Match s t u) : Match f t u := by
  induction m with
  | same => exact .same
  | lam _ ih => exact .lam ih
  | app _ _ ih jh => exact .app ih jh
  | piece ct cu e => exact .piece ct cu (h _ _ e)

theorem localOnly (p : α → Neighbours α → Prop) (x y : List α)
    (c : Scoped x.length t.term) : occurs p (x ++ y) t ↔ occurs p x t := by
  induction t generalizing x with
  | var z i => simp only [occurs,List.getElem?_append_left (show i < x.length from c)]
  | lam z t ih =>
    simp only [occurs]
    exact or_congr_right (ih (z :: x) c)
  | app z f t l r =>
    simp only [occurs]
    exact or_congr Iff.rfl (or_congr (l x c.1) (r x c.2))

def localInfo (p : α → Neighbours α → Prop) (t : Tree α) := (t.root,occurs p [] t)

theorem localMatch (p : α → Neighbours α → Prop) (m : Match (localInfo p) t u) (env : List α) :
    t.root = u.root ∧ (occurs p env t ↔ occurs p env u) := by
  induction m generalizing env with
  | same => exact ⟨rfl,Iff.rfl⟩
  | @lam _ _ z _ ih =>
    obtain ⟨e,h⟩ := ih (z :: env)
    exact ⟨rfl,by simp only [occurs,e,h]⟩
  | app _ _ l r =>
    obtain ⟨e,h⟩ := l env
    obtain ⟨a,b⟩ := r env
    exact ⟨rfl,by simp only [occurs,e,h,a,b]⟩
  | piece ct cu e =>
    exact ⟨congrArg Prod.fst e,(localOnly p [] env ct).trans
      ((iff_of_eq (congrArg Prod.snd e)).trans (localOnly p [] env cu).symm)⟩

end FrontierResearch.Monadic
