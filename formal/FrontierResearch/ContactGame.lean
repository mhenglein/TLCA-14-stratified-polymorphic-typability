import FrontierResearch.Capacity

/-! The contact rules inspect only calls, free tokens and traffic.
The machine computes new names from the board. -/
namespace FrontierResearch.Contact

inductive Reply where
  | call (keys : List Nat) (input output : Nat)
  | token (name : Nat)
  | star

inductive Msg where
  | post (channel : Nat) (reply : Reply)
  | probe (name budget channel : Nat)
  | transmit (ks : List Nat) (src dst : Nat)
  | replay (ks : List Nat) (src : Nat) (targets : Nat → Nat) (dst : Nat)

abbrev Board := List Msg
open Reply Msg

def Active (s : Board) (x : Nat) := ∃ u, post x u ∈ s

inductive Next (s : Board) : Nat → Nat → Prop where
  | left : post x (call ks a b) ∈ s → Next s a x
  | right : post x (call ks a b) ∈ s → Next s b x

inductive Leak (s : Board) (i : Nat) : Nat → Nat → Prop where
  | hit : post x (token i) ∈ s → Leak s i 0 x
  | left : post x (call ks a b) ∈ s → i ∉ ks → Leak s i (d-1) a → Leak s i d x
  | right : post x (call ks a b) ∈ s → i ∉ ks → Leak s i (d-1) b → Leak s i d x

structure Safe (s : Board) : Prop where
  stops : ∀ x, Acc (Next s) x
  probes : ∀ {i d x}, probe i d x ∈ s → ¬Leak s i d x

structure Quiet (s : Board) : Prop extends Safe s where
  agree : ∀ {x u v}, post x u ∈ s → post x v ∈ s → u = v
  asleep : ∀ {ks x y}, transmit ks x y ∈ s → ¬Active s x
  idle : ∀ {ks x r y}, replay ks x r y ∈ s → ¬Active s x ∧ ¬Active s y

def up (x : Nat) := 2*x+4
def cell (i : Nat) := 2*i+5

def move : Msg → Msg
  | post x (call ks a b) => post (up x) (call ks (up a) (up b))
  | post x (token i) => post (up x) (token i)
  | post x star => post (up x) star
  | probe i d x => probe i d (up x)
  | transmit ks x y => transmit ks (up x) (up y)
  | replay ks x r y => replay ks (up x) (up ∘ r) (up y)

def guard (ks : List Nat) (budget : Nat) (xs : List Nat) : Board :=
  ks.flatMap fun k => xs.map fun x => probe k budget x

def carriers (ks : List Nat) := ks.map fun k => post (cell k) (token k)

/-- Only the listed indices of the redirect map matter. The two
children always use the same map. -/
def twin (ks : List Nat) (r : Nat → Nat) (a b c d : Nat) : Board :=
  [replay ks a r c,replay ks b r d]

def Size (n : Nat) (ks : List Nat) := ks.Nodup ∧ ks.length = blockLimit n
def labels : Msg → List Nat
  | post _ (call ks _ _) | transmit ks _ _ | replay ks _ _ _ => ks
  | post _ (token i) | probe i _ _ => [i]
  | post _ star => []

/-- Reclaiming a vanished key is harmless. The two vectors for a job
are disjoint, and a contact consumes at most the first one. -/
def base (s : Board) := (s.flatMap labels).sum + 1
def lot (n k : Nat) := List.range' k (blockLimit n)
def early (n : Nat) (s : Board) := lot n (base s)
def late (n : Nat) (s : Board) := lot n (base s + blockLimit n)

theorem lotSize (n k : Nat) : Size n (lot n k) :=
  ⟨List.nodup_range' 1 (by decide),List.length_range'⟩

/-- An opponent can select any pair and either survivor. A transmission
only fires from an actual source reply. A replay can also be read back. -/
inductive Challenge : Option Reply → Msg → Board → Prop where
  | clash : post x u ∈ s → u ≠ w → Challenge (some u) (post x w) s
  | send : post x u ∈ s → Challenge (some u) (transmit ks x y) s
  | copy : (Active s x ∨ Active s y) → Challenge none (replay ks x r y) s

/-- Both calls answer to the same fresh names at the same two addresses. -/
def meeting (ks srcs js : List Nat) (f g : Nat → Nat) (a b c d : Nat) (s : Board) :=
  twin srcs (cell ∘ f) (up a) (up b) 0 1 ++
  twin js (cell ∘ g) (up c) (up d) 0 1 ++
  carriers ks ++ guard ks 0 [up a,up b,up c,up d] ++ s.map move

def sending (n : Nat) (ks js : List Nat) (x y : Nat) (s : Board) :=
  post (up x) (call ks 0 1) :: post (up y) (call js 2 3) ::
    (twin ks cell 0 1 2 3 ++ guard ks (n-1) [0,1] ++
      guard ks 0 (ks.map cell) ++ s.map move)

def copying (ks srcs : List Nat) (r : Nat → Nat) (x y : Nat) (s : Board) :=
  post (up x) (call ks 0 1) :: post (up y) (call ks 2 3) ::
    (twin srcs (up ∘ r) 0 1 2 3 ++ guard ks 0 (srcs.map (up ∘ r)) ++ s.map move)

/-- The slot of each key is fixed by its position. -/
def wire : List Nat → List Nat → Nat → Nat
  | i :: xs, j :: ys, x => if x = i then j else wire xs ys x
  | _, _, x => x

inductive Signal where
  | branch
  | name (i : Nat)
  | free

def signal : Reply → Signal
  | call .. => .branch
  | token i => .name i
  | star => .free

def Shows (s : Board) (x : Nat) (k : Signal) :=
  ∀ u, post x u ∈ s → signal u = k

def Both (s : Board) (x y : Nat) (k : Signal) := Shows s x k ∧ Shows s y k

/-- The observer removes only the challenged message. The remaining list s
is retained by every rule. Equality itself is a replay with no redirects. -/
inductive Answer (n : Nat) (ks : List Nat) : Option Reply → Msg → Board → Board → (Nat → Nat) → Prop where
  | meet : srcs.Nodup → js.Nodup → srcs.map (wire srcs ks) = ks →
      js.map (wire js ks) = ks →
      (∀ i ∈ srcs, i ∉ ks) → (∀ j ∈ js, j ∉ ks) →
      Answer n ks (some (call srcs a b)) (post x (call js c d)) s
        (meeting ks srcs js (wire srcs ks) (wire js ks) a b c d s) up
  | absorb : Answer n ks (some star) (transmit js x y) s s id
  | pass : i ∉ js → Answer n ks (some (token i)) (transmit js x y) s (post y (token i) :: s) id
  | release : i ∈ js → Answer n ks (some (token i)) (transmit js x y) s (post y star :: s) id
  | serve : Answer n ks (some (call srcs a b)) (transmit js x y) s (sending n ks js x y s) up
  | intercept : Shows s x (.name i) → i ∈ srcs → Answer n ks none (replay srcs x r y) s
      (post x (token i) :: replay [] y id (r i) :: s) id
  | echo : Both s x y (.name i) → i ∉ srcs →
      Answer n ks none (replay srcs x r y) s (post x (token i) :: post y (token i) :: s) id
  | stars : Both s x y .free →
      Answer n ks none (replay srcs x r y) s (post x star :: post y star :: s) id
  | calls : Both s x y .branch →
      (∀ k ∈ ks, k ∉ srcs) →
      Answer n ks none (replay srcs x r y) s (copying ks srcs r x y s) up

def Play (n : Nat) : Nat → Board → Prop
  | 0, s => Quiet s
  | d+1, s => Safe s ∧ ∀ {m t u}, s.Perm (m :: t) → Challenge u m t →
      ∃ r f, Answer n (early n s) u m t r f ∧ Play n d r

def Runs (n : Nat) (s : Board) := ∃ d, Play n d s

end FrontierResearch.Contact
