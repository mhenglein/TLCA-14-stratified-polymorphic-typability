import FrontierResearch.ParityWord

namespace FrontierResearch.Parity
open Term Hide Blot

/-- Reveal the whole tree. At depth two or more only references to
the nearest two binders may vary. Every free name stays fixed. -/
inductive Near : Nat → Term → Term → Prop where
  | same : Near d t t
  | link : 2 ≤ d → i < 2 → j < 2 → Near d (.var i) (.var j)
  | lam : Near (d+1) t u → Near d (.lam t) (.lam u)
  | app : Near d f g → Near d t u → Near d (.app f t) (.app g u)

def look : List Side → Term → Option Nat
  | [], .var i => some i
  | .body :: p, .lam t => look p t
  | .fn :: p, .app f _ => look p f
  | .arg :: p, .app _ x => look p x
  | _, _ => none

/-- A certificate is a set of exact left positions that force the alarm,
once the data in Near and the entire right operand are known. -/
def Forces (alarm : Term → Term → Prop) (f x : Term) (ps : List (List Side)) :=
  ∀ g, Near 0 f g → (∀ p ∈ ps, look p f = look p g) → alarm g x

def Local (r : Nat) (alarm : Term → Term → Prop) :=
  ∀ f x, alarm f x → ∃ ps, ps.length ≤ r ∧ Forces alarm f x ps

/-- A varying leaf in these trees depends on just one bit. -/
inductive Family : Nat → (Word → Term) → Prop where
  | fixed (t : Term) : Family d (fun _ => t)
  | bit (j : Nat) (v : Bool → Nat) (a : 2 ≤ d) (b : ∀ c, v c < 2) :
    Family d (fun w => .var (v (w j)))
  | lam : Family (d+1) f → Family d (fun w => .lam (f w))
  | app : Family d f → Family d g → Family d (fun w => .app (f w) (g w))

theorem Family.near (a : Family d f) (v w : Word) : Near d (f v) (f w) := by
  induction a with
  | fixed => exact .same
  | bit _ _ e c => exact .link e (c _) (c _)
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r

theorem Family.read (a : Family d f) (p : List Side) :
    ∃ i, ∀ v w : Word, v i = w i → look p (f v) = look p (f w) := by
  induction a generalizing p with
  | fixed => exact ⟨0,fun _ _ _ => rfl⟩
  | bit j _ _ _ => exact ⟨j,fun v w e => by simp only [e]⟩
  | lam _ ih =>
    match p with
    | .body :: p => exact ih p
    | [] | .fn :: _ | .arg :: _ => exact ⟨0,fun _ _ _ => rfl⟩
  | app _ _ l r =>
    match p with
    | .fn :: p => exact l p
    | .arg :: p => exact r p
    | [] | .body :: _ => exact ⟨0,fun _ _ _ => rfl⟩

/-- Repeat the identical cuts and free names on every completion.
This includes erasing just one of the two varying leaves. -/
theorem Family.mirror (a : Family d f) (e : Thin d (f w) t) :
    ∃ g, Family d g ∧ g w = t ∧ ∀ v, Thin d (f v) (g v) := by
  induction a generalizing t with
  | fixed => exact ⟨_,.fixed t,rfl,fun _ => e⟩
  | bit j v b c =>
    cases e with
    | hole r => exact ⟨_,.fixed _,rfl,fun _ => .hole r⟩
    | var => exact ⟨_,.bit j v b c,rfl,fun _ => .var⟩
  | lam _ ih =>
    cases e with
    | hole r => exact ⟨_,.fixed _,rfl,fun _ => .hole r⟩
    | lam q =>
      obtain ⟨_,m,rfl,u⟩ := ih q
      exact ⟨_,.lam m,rfl,fun v => .lam (u v)⟩
  | app _ _ l r =>
    cases e with
    | hole y => exact ⟨_,.fixed _,rfl,fun _ => .hole y⟩
    | app p q =>
      obtain ⟨_,m,rfl,u⟩ := l p
      obtain ⟨_,b,rfl,z⟩ := r q
      exact ⟨_,.app m b,rfl,fun v => .app (u v) (z v)⟩

theorem Family.split (a : Family d f) (i : Nat) :
    Family d (fun w => splitAtVar i (f w)) := by
  induction a generalizing i with
  | fixed => exact .fixed _
  | bit j v h g => exact .bit j v h g
  | lam _ ih => exact .lam (ih _)
  | app _ _ l r => exact .app (.app (.fixed _) (l i)) (r i)

theorem group (h d : Nat) : Family d (fun w => input w h) := by
  refine .app (.fixed _) (.app (.app ?_ (.fixed _)) (.fixed _))
  induction h with
  | zero => exact .fixed _
  | succ h ih =>
    have m : 2 ≤ d+1+1+1 := by omega
    exact .app (.lam (.lam (.lam (.app (.app (.fixed _)
      (.bit h (fun c => if c then 0 else 1) m (by decide)))
      (.bit h (fun c => if c then 1 else 0) m (by decide)))))) ih

def left (n h : Nat) (w : Word) := Term.lam (Padding.body (n-1) (input w h))
def right (n : Nat) := (Computed.supplier (n-1)).discard

theorem family (n h : Nat) : Family 0 (left n h) := by
  have payloadEq (w : Word) :
      (payload (input w h)).shift =
        .lam (.lam (.lam (.app (.var 0) (splitAtVar 2 (input w h))))) := by
    have z := Nat.eq_zero_of_le_zero ((scopedIff _).mp (closed w h))
    rw [shift,(payloadForm _).1.keepRen (by simp),payload,closeSlots,z]
    rfl
  unfold left Padding.body Padding.useTwice Term.discard
  simp only [payloadEq]
  exact .lam (.app (.fixed _) (.app (.fixed _)
    (.lam (.lam (.lam (.lam (.app (.fixed _) ((group _ _).split _))))))))

end FrontierResearch.Parity
