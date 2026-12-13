import FrontierResearch.ContactWalkPick

/-! Generate actual successors. No data describing a proposed run or
predicted result is supplied. -/
namespace FrontierResearch.Contact.Walk
open Msg Reply Job

def enter (js ks : List Nat) (q : List Job) (s : Board) :
    Job → Option (List Job × Board)
  | run e (.var i) x => e[i]?.map fun a =>
    (push q,transmit js (up a) (up x) :: protect js e s)
  | run e (.lam t) x => some
    (run (0 :: env e) t 1 :: push q,post (up x) (call js 0 1) :: protect js e s)
  | run e (.app (.lam t) u) x => some
    (run (env e) u 0 :: run (0 :: env e) t 1 :: push q,
      transmit js 1 (up x) :: protect js e s)
  | run e (.app f u) x => some
    (run (env e) f 2 :: run (env e) u 0 :: push q,
      post 2 (call ks 0 1) :: transmit js 1 (up x) ::
        (guard ks 0 [0,1] ++ protect js e s))

theorem entered : enter js ks q s j = some (r,b) ↔ Step js ks j q s r b := by
  constructor
  · cases j with
    | run e t x =>
      cases t with
      | var i =>
        simp only [enter,Option.map_eq_some_iff,Prod.mk.injEq]
        rintro ⟨a,h,rfl,rfl⟩
        exact .var h
      | lam => intro h; cases h; exact .lambda
      | app f u =>
        cases f <;> intro h <;> cases h <;> first | exact .beta | exact .apply trivial
  · intro h
    cases h with
    | var m => simp [enter,m]
    | lambda | beta => rfl
    | @apply f _ _ _ _ _ p => cases f <;> first | rfl | contradiction

def admits (s : Board) (x : Nat) (k : Signal) :=
  (posts s x).all fun u => decide (signal u = k)

theorem accepts : admits s x k = true ↔ Shows s x k := by
  simp [admits,Shows,posted]

def offer (p : Prop) [Decidable p] (s : Board) : List Board := if p then [s] else []

theorem offered {p : Prop} [Decidable p] : b ∈ offer p s ↔ p ∧ b = s := by
  unfold offer; split <;> simp_all

def intercepts (s : Board) (x y : Nat) (r : Nat → Nat) (i : Nat) :=
  offer (admits s x (.name i) = true)
    (post x (token i) :: replay [] y id (r i) :: s)

def ordinary (ks srcs : List Nat) (s : Board) (x y : Nat) (r : Nat → Nat) :
    Signal → List Board
  | .name i => offer (admits s x (.name i) = true ∧ admits s y (.name i) = true ∧ i ∉ srcs)
      (post x (token i) :: post y (token i) :: s)
  | .free => offer (admits s x .free = true ∧ admits s y .free = true)
      (post x star :: post y star :: s)
  | .branch => offer (admits s x .branch = true ∧ admits s y .branch = true ∧
      ∀ k ∈ ks, k ∉ srcs) (copying ks srcs r x y s)

/-- A forward source fixes the signal. Otherwise use the first
destination signal, and also check the possible interceptions. -/
def copies (ks srcs : List Nat) (s : Board) (x y : Nat) (r : Nat → Nat) :=
  let us := posts s x ++ posts s y
  let plain := match us with
    | [] => []
    | u :: _ => ordinary ks srcs s x y r (signal u)
  plain ++ srcs.flatMap (intercepts s x y r)

def actions (n : Nat) (ks : List Nat) (s : Board) :
    Msg → Option Reply → List Board
  | post _ (call js c d), some (call srcs a b) =>
      offer (srcs.Nodup ∧ js.Nodup ∧ srcs.map (wire srcs ks) = ks ∧
        js.map (wire js ks) = ks ∧ (∀ i ∈ srcs, i ∉ ks) ∧ (∀ j ∈ js, j ∉ ks))
        (meeting ks srcs js (wire srcs ks) (wire js ks) a b c d s)
  | transmit _ _ _, some star => [s]
  | transmit js _ y, some (token i) =>
      [post y (if i ∈ js then star else token i) :: s]
  | transmit js x y, some (call _ _ _) => [sending n ks js x y s]
  | replay srcs x r y, none => copies ks srcs s x y r
  | _, _ => []

theorem plainSound (a : b ∈ ordinary ks srcs s x y r k) :
    ∃ f, Answer n ks none (replay srcs x r y) s b f := by
  cases k <;> simp only [ordinary,offered,accepts] at a
  · obtain ⟨⟨p,q,z⟩,rfl⟩ := a
    exact ⟨_,.calls ⟨p,q⟩ z⟩
  · obtain ⟨⟨p,q,z⟩,rfl⟩ := a
    exact ⟨_,.echo ⟨p,q⟩ z⟩
  · obtain ⟨⟨p,q⟩,rfl⟩ := a
    exact ⟨_,.stars ⟨p,q⟩⟩

theorem copySound (a : b ∈ copies ks srcs s x y r) :
    ∃ f, Answer n ks none (replay srcs x r y) s b f := by
  unfold copies at a
  rcases List.mem_append.mp a with h | h
  · split at h
    · contradiction
    exact plainSound h
  obtain ⟨i,p,u⟩ := List.mem_flatMap.mp h
  obtain ⟨j,rfl⟩ := offered.mp u
  exact ⟨_,.intercept (accepts.mp j) p⟩

theorem actionSound (c : Challenge u m s) (a : b ∈ actions n ks s m u) :
    ∃ f, Answer n ks u m s b f := by
  cases c with
  | @clash _ x u w _ _ =>
    cases u <;> cases w <;> simp only [actions,List.not_mem_nil] at a
    all_goals try contradiction
    obtain ⟨⟨p,q,e,z,d,g⟩,rfl⟩ := offered.mp a
    exact ⟨_,.meet p q e z d g⟩
  | @send _ x u js _ _ =>
    cases u with
    | star => cases List.mem_singleton.mp a; exact ⟨_,.absorb⟩
    | call => cases List.mem_singleton.mp a; exact ⟨_,.serve⟩
    | token i =>
      rw [actions,List.mem_singleton] at a
      subst b
      split
      · exact ⟨_,.release (by assumption)⟩
      · exact ⟨_,.pass (by assumption)⟩
  | copy => exact copySound a

theorem includePlain (a : Active s x ∨ Active s y) (p : Both s x y k)
    (h : b ∈ ordinary ks srcs s x y r k) : b ∈ copies ks srcs s x y r := by
  unfold copies
  apply List.mem_append_left
  have ex : ∃ u, u ∈ posts s x ++ posts s y := by
    rcases a with ⟨_,m⟩ | ⟨_,m⟩
    · exact ⟨_,List.mem_append_left _ (posted.mpr m)⟩
    · exact ⟨_,List.mem_append_right _ (posted.mpr m)⟩
  cases e : posts s x ++ posts s y with
  | nil => simp [e] at ex
  | cons u t =>
    have m : u ∈ posts s x ++ posts s y := by rw [e]; exact List.mem_cons_self
    have f : signal u = k :=
      (List.mem_append.mp m).elim (fun a => p.1 _ (posted.mp a)) (fun a => p.2 _ (posted.mp a))
    simpa only [f] using h

theorem actionComplete (c : Challenge u m s) (a : Answer n ks u m s b f) :
    b ∈ actions n ks s m u := by
  cases a with
  | meet p q e z d g => exact offered.mpr ⟨⟨p,q,e,z,d,g⟩,rfl⟩
  | absorb | serve => exact List.mem_cons_self
  | pass h | release h => simp [actions,h]
  | intercept p m =>
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_,m,offered.mpr ⟨accepts.mpr p,rfl⟩⟩)
  | echo p i | calls p i =>
    cases c with
    | copy a => exact includePlain a p (offered.mpr ⟨⟨accepts.mpr p.1,accepts.mpr p.2,i⟩,rfl⟩)
  | stars p =>
    cases c with
    | copy a => exact includePlain a p (offered.mpr ⟨⟨accepts.mpr p.1,accepts.mpr p.2⟩,rfl⟩)

end FrontierResearch.Contact.Walk
