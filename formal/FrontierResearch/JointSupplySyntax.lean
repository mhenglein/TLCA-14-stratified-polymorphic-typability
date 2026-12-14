import FrontierResearch.MixedCloseExact

namespace FrontierResearch.JointSupply
open Term Ty Span MixedLower

/-- The available names include local bindings. A delay adds an unused
lambda. A binding adds the actual argument as a new available name. -/
inductive Expr : Nat → Type where
  | slot (i : Fin m) : Expr m
  | later (t : Expr m) : Expr m
  | join (f a : Expr m) : Expr m
  | bind (a : Expr m) (body : Expr (m+1)) : Expr m
  deriving Repr

def push (x : α) (s : Fin m → α) : Fin (m+1) → α := Fin.cases x s

@[simp] theorem pushZero (x : α) (s : Fin m → α) : push x s 0 = x := rfl
@[simp] theorem pushSucc (x : α) (s : Fin m → α) (i : Fin m) :
    push x s i.succ = s i := by simp [push]

def under (s : Fin m → Term) := push (.var 0) (fun i => (s i).shift)

def Expr.term (s : Fin m → Term) : Expr m → Term
  | .slot i => s i
  | .later t => (term s t).discard
  | .join f a => .app (term s f) (term s a)
  | .bind a t => .app (.lam (term (under s) t)) (term s a)

def names (m : Nat) : Fin m → Term := fun i => .var i.val

def collect (s : Fin m → Term) : List (Expr m) → Term
  | [] => .var 0
  | t :: ts => .app (collect s ts) (t.term s).shift

def program (r : Nat → Nat) (ts : List (Expr m)) :=
  Overlap.block m (fun i => first (r i)) (.lam (collect (names m) ts))

/-- The intermediate relation is used only in the proof. There is no
independent choice of a row for a use of a locally bound value. -/
inductive Read (n : Nat) : {m : Nat} → (Fin m → Series) → Expr m → Series → Prop where
  | slot {s : Fin m → Series} : Valid n b → Link n (s i) b → Read n s (.slot i) b
  | later : Valid n b → Read n s t u → Link n u (b.drop 1) → Read n s (.later t) b
  | join : Valid n b → Read n s f u → Read n s t v → Link n (u.drop 1) b →
      Call n u v → Read n s (.join f t) b
  | bind : Valid n b → Read n s a u → Read n (push u s) t v → Link n v b →
      Read n s (.bind a t) b

theorem Read.valid (h : Read n s t b) : Valid n b := by cases h <;> assumption

theorem Read.change (h : Read n s t b) (l : Link n b c) (g : Valid n c) :
    Read n s t c := by
  cases h with
  | slot _ e => exact .slot g (e.trans l)
  | later _ a e => exact .later g a (e.trans (l.drop 1))
  | join _ f a e q => exact .join g f a (e.trans l) q
  | bind _ a t e => exact .bind g a t (e.trans l)

theorem pushAll {P : α → Prop} {s : Fin m → α} (p : P x) (h : ∀ i, P (s i)) :
    ∀ i, P (push x s i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact p
  | succ i => simpa using h i

theorem Read.present (v : Read n s t b) (h : ∀ i, Present (s i)) : Present b := by
  induction v with
  | @slot _ _ i _ _ l =>
    obtain ⟨d,k,w⟩ := h i
    exact ⟨d,k,l.send _ _ w⟩
  | later _ _ l ih =>
    obtain ⟨d,k,w⟩ := ih h
    exact ⟨1+d,k,l.send _ _ w⟩
  | @join _ _ _ _ u _ _ _ _ _ l q ihf iht =>
    obtain ⟨d,k,w⟩ := ihf h
    cases d with
    | succ d =>
      rw [Nat.add_comm] at w
      exact ⟨d,k,l.send _ _ w⟩
    | zero =>
      obtain ⟨d,j,p⟩ := iht h
      have z : u.hit (k+1+d) j := (q k w).2.send _ _ p
      rw [show k+1+d=1+(k+d) by omega] at z
      exact ⟨k+d,j,l.send _ _ z⟩
  | bind _ _ _ l iha ihb =>
    obtain ⟨d,k,w⟩ := ihb (pushAll (iha h) h)
    exact ⟨d,k,l.send _ _ w⟩

theorem Read.tall (v : Read n s t b) (h : ∀ i, Present (s i)) : n ≤ b.height := by
  obtain ⟨d,k,w⟩ := v.present h
  obtain ⟨_,_⟩ := v.valid.room d k w
  omega

def Possible (n : Nat) (r : Nat → Nat) (ts : List (Expr m)) :=
  ∃ s : Fin m → Series, (∀ i, Valid n (s i) ∧ (s i).hit 0 (r i.val)) ∧
    ∀ t ∈ ts, ∃ b, Read n s t b

end FrontierResearch.JointSupply
