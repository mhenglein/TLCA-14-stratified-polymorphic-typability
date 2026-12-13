import FrontierResearch.ContactClock

/-! The same partial policy is used at all starting terms. It sees a
position (queue and board) and a demand. Neither history nor an
externally supplied time allowance enters the rule. -/
namespace FrontierResearch.Contact
open Msg Reply

def menu : Demand → List (Option Nat)
  | .event (replay xs ..) _ none => none :: xs.map some
  | _ => [none]

def choice : Demand → Board → Option Nat
  | .event (replay ..) _ none, b => ticket b
  | _, _ => none

theorem choices (e : Enabled q s a) (p : Responds n q s a r b) :
    choice a b ∈ menu a := by
  cases a with
  | job => exact List.mem_cons_self
  | event m t u =>
    obtain ⟨_,h,_⟩ := p
    rw [Enabled] at e
    cases e.2 with
    | clash | send => exact List.mem_cons_self
    | copy => exact tickets h

theorem forced (e : Enabled q s a) (p : Responds n q s a r b)
    (t : Responds n q s a u c) (k : choice a b = choice a c) :
    r = u ∧ b = c := by
  cases a with
  | job => exact Step.unique p t
  | event m tail z =>
    obtain ⟨f,h,rfl⟩ := p
    obtain ⟨g,w,rfl⟩ := t
    rw [Enabled] at e
    have eq : b = c ∧ f = g := by
      cases e.2 with
      | clash | send => exact dispatched h w
      | copy v => exact routed v h w k
    rw [eq.1,eq.2]
    exact ⟨rfl,rfl⟩

inductive First (P : α → Prop) : List α → α → Prop where
  | yes : P a → First P (a :: t) a
  | skip : ¬P a → First P t b → First P (a :: t) b

theorem First.get (h : First P xs a) : P a := by
  induction h with
  | yes p => exact p
  | skip _ _ ih => exact ih

theorem First.unique (h : First P xs a) (p : First P xs b) : a = b := by
  induction h with
  | yes q => cases p <;> first | rfl | contradiction
  | skip f _ ih => cases p with
    | yes => contradiction
    | skip _ t => exact ih t

theorem firstHit (P : α → Prop) (m : a ∈ xs) (h : P a) : ∃ x, First P xs x := by
  induction xs with
  | nil => contradiction
  | cons b t ih =>
    by_cases p : P b
    · exact ⟨_,.yes p⟩
    rcases List.mem_cons.mp m with rfl | g
    · contradiction
    obtain ⟨x,w⟩ := ih g
    exact ⟨_,.skip p w⟩

def Least (P : Nat → Prop) (d : Nat) := P d ∧ ∀ i, P i → d ≤ i

theorem leastOf (P : Nat → Prop) (h : P d) : ∃ k, Least P k := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases p : ∃ k, k < d ∧ P k
    · obtain ⟨k,l,w⟩ := p
      exact ih k l w
    exact ⟨d,h,fun i q => Nat.le_of_not_lt (fun g => p ⟨i,g,q⟩)⟩

def Beats (n : Nat) (q : List Job) (s : Board) (a : Demand) (d : Nat) (z : Option Nat) :=
  ∃ r b, Responds n q s a r b ∧ choice a b = z ∧ Within n d r b

/-- At the least possible total time d+1 take the first route which can
finish in d. A plain copy precedes keys in their given slot order. -/
def Policy (n : Nat) (q : List Job) (s : Board) (a : Demand) (r : List Job) (b : Board) :=
  Responds n q s a r b ∧ ∃ d, Least (fun i => Within n i q s) (d+1) ∧
    First (Beats n q s a d) (menu a) (choice a b)

theorem Policy.unique (e : Enabled q s a)
    (p : Policy n q s a r b) (t : Policy n q s a u c) : r = u ∧ b = c := by
  obtain ⟨h,d,w,k⟩ := p
  obtain ⟨g,j,z,l⟩ := t
  have eq := Nat.le_antisymm (w.2 _ z.1) (z.2 _ w.1)
  cases Nat.succ.inj eq
  exact forced e h g (k.unique l)

theorem chooseNow (h : Within n (d+1) q s) (e : Enabled q s a) :
    ∃ r b, Policy n q s a r b ∧ Within n d r b := by
  obtain ⟨k,z⟩ := leastOf (fun i => Within n i q s) h
  cases k with
  | zero => exact (z.1.2 a e).elim
  | succ k =>
    obtain ⟨r,b,u,w⟩ := z.1.2 a e
    obtain ⟨t,j⟩ := firstHit (Beats n q s a k) (choices e u) ⟨r,b,u,rfl,w⟩
    obtain ⟨r',b',v,eq,l⟩ := j.get
    subst t
    exact ⟨_,_,⟨v,k,z,j⟩,l.mono (Nat.le_of_succ_le_succ (z.2 _ h))⟩

/-- An observer still chooses when and where to interrupt. The answer
is required to be unique and to follow the same policy on every turn. -/
def Follows (n : Nat) : Nat → List Job → Board → Prop
  | 0, q, s => Safe s ∧ ∀ a, ¬Enabled q s a
  | d+1, q, s => Safe s ∧ ∀ a, Enabled q s a →
      ∃ r b, Policy n q s a r b ∧
        (∀ u c, Policy n q s a u c → r = u ∧ b = c) ∧ Follows n d r b

theorem positional : Follows n d q s ↔ Within n d q s := by
  induction d generalizing q s with
  | zero => rfl
  | succ d ih =>
    constructor
    · intro h
      refine ⟨h.1,fun a e => ?_⟩
      obtain ⟨r,b,p,_,w⟩ := h.2 a e
      exact ⟨r,b,p.1,ih.mp w⟩
    · intro h
      refine ⟨h.1,fun a e => ?_⟩
      obtain ⟨r,b,p,w⟩ := chooseNow h e
      exact ⟨r,b,p,fun _ _ g => p.unique e g,ih.mpr w⟩

/-- A single execution following the same history-free policy. -/
inductive Executed (n : Nat) : List Job → Board → Prop where
  | endRun : Quiet s → Executed n [] s
  | next : Enabled q s a → Policy n q s a r b → Executed n r b → Executed n q s

def FiniteTime (n : Nat) (t : Term) := ∃ d, Follows n d [initial t] []

end FrontierResearch.Contact
