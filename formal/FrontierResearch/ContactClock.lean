import FrontierResearch.ContactChoice

/-! One clock for all jobs and contacts together. Only untyped objects
occur in this file. The finite lists cover even arbitrary reorderings. -/
namespace FrontierResearch.Contact
open Msg Reply

inductive Demand where
  | job (j : Job) (rest : List Job)
  | event (m : Msg) (rest : Board) (seen : Option Reply)

def Enabled (q : List Job) (s : Board) : Demand → Prop
  | .job j t => q.Perm (j :: t)
  | .event m t u => s.Perm (m :: t) ∧ Challenge u m t

def Responds (n : Nat) (q : List Job) (s : Board) : Demand → List Job → Board → Prop
  | .job j t, r, b => Step (early n s) (late n s) j t s r b
  | .event m t u, r, b =>
    ∃ f, Answer n (early n s) u m t b f ∧ r = q.map (shift f)

def Within (n : Nat) : Nat → List Job → Board → Prop
  | 0, q, s => Safe s ∧ ∀ a, ¬Enabled q s a
  | d+1, q, s => Safe s ∧ ∀ a, Enabled q s a →
      ∃ r b, Responds n q s a r b ∧ Within n d r b

def Live (n : Nat) (q : List Job) (s : Board) := ∃ d, Within n d q s

theorem Within.more (h : Within n d q s) : Within n (d+1) q s := by
  induction d generalizing q s with
  | zero => exact ⟨h.1,fun a e => (h.2 a e).elim⟩
  | succ d ih =>
    refine ⟨h.1,fun a e => ?_⟩
    obtain ⟨r,b,w,g⟩ := h.2 a e
    exact ⟨r,b,w,ih g⟩

theorem Within.mono (h : Within n d q s) (e : d ≤ k) : Within n k q s := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih.more

/-- All lists up to length d on this finite alphabet suffice. -/
def words (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => [] :: xs.flatMap fun x => (words xs k).map (x :: ·)

theorem wordMem {xs ys : List α} (h : ys ⊆ xs) (l : ys.length ≤ d) :
    ys ∈ words xs d := by
  induction d generalizing ys with
  | zero =>
    cases ys with
    | nil => exact List.mem_cons_self
    | cons => simp at l
  | succ k ih =>
    cases ys with
    | nil => exact List.mem_cons_self
    | cons y ys =>
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨y,h List.mem_cons_self,
        List.mem_map_of_mem (f := (y :: ·))
          (ih (fun _ m => h (List.mem_cons_of_mem _ m)) (by simpa using l))⟩

theorem covered {xs ys : List α} (h : xs.Perm (i :: ys)) :
    i ∈ xs ∧ ys ∈ words xs xs.length :=
  ⟨h.mem_iff.mpr List.mem_cons_self,wordMem (fun _ m =>
    h.mem_iff.mpr (List.mem_cons_of_mem _ m)) (by rw [h.length_eq]; simp)⟩

def seen : Msg → Option Reply
  | post _ u => some u
  | _ => none

def menus (q : List Job) (s : Board) : List Demand :=
  (q.flatMap fun j => (words q q.length).map (Demand.job j)) ++
  s.flatMap fun m => (words s s.length).flatMap fun t =>
    (none :: s.map seen).map (Demand.event m t)

theorem offered (h : Enabled q s a) : a ∈ menus q s := by
  cases a with
  | job j t =>
    obtain ⟨p,u⟩ := covered (show q.Perm (j :: t) from h)
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨j,p,List.mem_map_of_mem u⟩)
  | event m t u =>
    rw [Enabled] at h
    obtain ⟨p,w⟩ := covered h.1
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨m,p,List.mem_flatMap.mpr
      ⟨t,w,List.mem_map_of_mem (f := Demand.event m t) ?_⟩⟩)
    obtain ⟨perm,c⟩ := h
    cases c with
    | copy => exact List.mem_cons_self
    | clash x _ | send x =>
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := seen)
        (perm.mem_iff.mpr (List.mem_cons_of_mem _ x)))

/-- No uniformity in the original choice of successor deadlines is required. -/
theorem oneClock (z : Safe s)
    (h : ∀ a, Enabled q s a → ∃ r b, Responds n q s a r b ∧ Live n r b) :
    Live n q s := by
  have cover (l : List Demand) : ∃ d, ∀ a ∈ l, Enabled q s a →
      ∃ r b, Responds n q s a r b ∧ Within n d r b := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons a t ih =>
      obtain ⟨d,f⟩ := ih
      by_cases e : Enabled q s a
      · obtain ⟨r,b,p,k,g⟩ := h a e
        refine ⟨max k d,fun j m w => ?_⟩
        rcases List.mem_cons.mp m with rfl | l
        · exact ⟨r,b,p,g.mono (Nat.le_max_left _ _)⟩
        obtain ⟨u,v,x,y⟩ := f _ l w
        exact ⟨u,v,x,y.mono (Nat.le_max_right _ _)⟩
      · refine ⟨d,fun j m w => ?_⟩
        rcases List.mem_cons.mp m with rfl | l
        · exact (e w).elim
        exact f _ l w
  obtain ⟨d,f⟩ := cover (menus q s)
  exact ⟨d+1,z,fun a m => f _ (offered m) m⟩

theorem Quiet.inactive (p : Quiet s) (e : s.Perm (m :: t)) (h : Challenge u m t) : False := by
  have g := e.mem_iff.mpr (List.mem_cons_self (a := m))
  have lift : ∀ {a}, a ∈ t → a ∈ s := fun w => e.mem_iff.mpr (List.mem_cons_of_mem _ w)
  cases h with
  | clash k ne => exact ne (p.agree (lift k) g)
  | send k => exact p.asleep g ⟨_,lift k⟩
  | copy a =>
    rcases a with ⟨_,k⟩ | ⟨_,k⟩
    · exact (p.idle g).1 ⟨_,lift k⟩
    · exact (p.idle g).2 ⟨_,lift k⟩

theorem Play.live (h : Play n d s) : Live n [] s := by
  induction d generalizing s with
  | zero =>
    have q : Quiet s := h
    refine ⟨0,q.toSafe,?_⟩
    rintro (⟨_,_⟩ | ⟨m,t,u⟩) e
    · rw [Enabled] at e; have := e.length_eq; simp at this
    · exact q.inactive e.1 e.2
  | succ d ih =>
    apply oneClock h.1
    rintro (⟨_,_⟩ | ⟨m,t,u⟩) e
    · rw [Enabled] at e; have := e.length_eq; simp at this
    · obtain ⟨b,f,p,r⟩ := h.2 e.1 e.2
      exact ⟨[],b,⟨f,p,rfl⟩,ih r⟩

theorem Round.live {P : List Job → Board → Prop} (a : Round n P d q s)
    (ih : ∀ {q s}, P q s → Live n q s) : Live n q s := by
  induction d generalizing q s with
  | zero =>
    have w : Quiet s := a.2
    apply oneClock w.toSafe
    rintro (⟨j,t⟩ | ⟨m,t,u⟩) e
    · obtain ⟨r,b,p,z⟩ := a.1 e
      exact ⟨r,b,p,ih z⟩
    · exact (w.inactive e.1 e.2).elim
  | succ d step =>
    apply oneClock a.2.1
    rintro (⟨j,t⟩ | ⟨m,t,u⟩) e
    · obtain ⟨r,b,p,z⟩ := a.1 e
      exact ⟨r,b,p,ih z⟩
    · obtain ⟨b,f,p,r⟩ := a.2.2 e.1 e.2
      exact ⟨_,b,⟨f,p,rfl⟩,step r⟩

theorem Against.live (h : Against n k q s) : Live n q s := by
  induction k generalizing q s with
  | zero =>
    rw [Against] at h
    obtain ⟨rfl,_,a⟩ := h
    exact a.live
  | succ k ih =>
    rw [Against] at h
    obtain ⟨_,a⟩ := h
    exact a.live (fun g => ih g)

end FrontierResearch.Contact
