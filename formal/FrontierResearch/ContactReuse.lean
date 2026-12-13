import FrontierResearch.ContactFront

/-! Reusing identical frontier positions is sound.  The comparison is
conservative: replay messages are never equal because their target function
has no executable equality. -/
namespace FrontierResearch.Contact.Trial
open Msg Reply

def sameReply : Reply → Reply → Bool
  | .call ks a b, .call ls c d => decide (ks = ls) && decide (a = c) && decide (b = d)
  | .token i, .token j => decide (i = j)
  | .star, .star => true
  | _, _ => false

def sameJob : Job → Job → Bool
  | .run e t x, .run f u y => decide (e = f) && decide (t = u) && decide (x = y)

def sameMsg : Msg → Msg → Bool
  | .post x u, .post y v => decide (x = y) && sameReply u v
  | .probe i d x, .probe j e y => decide (i = j) && decide (d = e) && decide (x = y)
  | .transmit ks x y, .transmit ls u v =>
      decide (ks = ls) && decide (x = u) && decide (y = v)
  | .replay .., .replay .. => false
  | _, _ => false

def sameJobs : List Job → List Job → Bool
  | [], [] => true
  | x :: xs, y :: ys => sameJob x y && sameJobs xs ys
  | _, _ => false

def sameBoard : Board → Board → Bool
  | [], [] => true
  | x :: xs, y :: ys => sameMsg x y && sameBoard xs ys
  | _, _ => false

def samePosition (x y : Position) : Bool :=
  sameJobs x.1 y.1 && sameBoard x.2 y.2

theorem sameReply_eq {u v : Reply} (h : sameReply u v = true) : u = v := by
  cases u <;> cases v <;> simp [sameReply, and_assoc] at h ⊢ <;> assumption

theorem sameJob_eq {u v : Job} (h : sameJob u v = true) : u = v := by
  cases u <;> cases v <;> simp [sameJob, and_assoc] at h ⊢ <;> assumption

theorem sameMsg_eq {u v : Msg} (h : sameMsg u v = true) : u = v := by
  cases u <;> cases v <;> simp [sameMsg] at h
  all_goals try contradiction
  case post.post =>
    rcases h with ⟨rfl, h⟩
    cases sameReply_eq h
    rfl
  case probe.probe =>
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    rfl
  case transmit.transmit =>
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    rfl

theorem sameJobs_eq {xs ys : List Job} (h : sameJobs xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [sameJobs] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [sameJobs] at h
    | cons y ys =>
      simp only [sameJobs, Bool.and_eq_true_iff] at h
      rw [sameJob_eq h.1, ih h.2]

theorem sameBoard_eq {xs ys : Board} (h : sameBoard xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [sameBoard] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [sameBoard] at h
    | cons y ys =>
      simp only [sameBoard, Bool.and_eq_true_iff] at h
      rw [sameMsg_eq h.1, ih h.2]

theorem samePosition_eq {x y : Position} (h : samePosition x y = true) : x = y := by
  rcases x with ⟨q,s⟩
  rcases y with ⟨r,t⟩
  simp only [samePosition, Bool.and_eq_true_iff] at h
  rw [sameJobs_eq h.1, sameBoard_eq h.2]

def hasSame (eq : α → α → Bool) (x : α) : List α → Bool
  | [] => false
  | y :: ys => eq x y || hasSame eq x ys

def reuse (eq : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
    let ys := reuse eq xs
    if hasSame eq x ys then ys else x :: ys

theorem hasSame_eq (sound : ∀ {x y}, eq x y = true → x = y)
    (h : hasSame eq x xs = true) : ∃ y ∈ xs, x = y := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [hasSame, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨y, List.mem_cons_self, sound h⟩
    · obtain ⟨z,m,e⟩ := ih h
      exact ⟨z, List.mem_cons_of_mem _ m, e⟩

theorem reuse_mem_iff {α : Type _} {eq : α → α → Bool} {xs : List α} {z : α}
    (sound : ∀ {x y}, eq x y = true → x = y) :
    z ∈ reuse eq xs ↔ z ∈ xs := by
  induction xs generalizing z with
  | nil => simp [reuse]
  | cons x xs ih =>
    let ys := reuse eq xs
    cases h : hasSame eq x ys with
    | false =>
      change z ∈ (if hasSame eq x ys = true then ys else x :: ys) ↔ z ∈ x :: xs
      simp [h]
      constructor
      · intro m
        rcases m with rfl | m
        · exact Or.inl rfl
        · exact Or.inr ((ih (z := z)).mp m)
      · intro m
        rcases m with rfl | m
        · exact Or.inl rfl
        · exact Or.inr ((ih (z := z)).mpr m)
    | true =>
      have hx : x ∈ ys := by
        obtain ⟨y,m,e⟩ := hasSame_eq sound h
        exact e ▸ m
      change z ∈ (if hasSame eq x ys = true then ys else x :: ys) ↔ z ∈ x :: xs
      simp [h]
      constructor
      · exact fun m => Or.inr ((ih (z := z)).mp m)
      · intro m
        rcases m with rfl | m
        · exact hx
        · exact (ih (z := z)).mpr m

def reuseNext {α : Type _} (eq : α → α → Bool) (next : α → Option (List α)) (x : α) :
    Option (List α) := (next x).map (reuse eq)

theorem all_reuse_eq {α : Type _} {eq : α → α → Bool} {xs : List α}
    (sound : ∀ {x y}, eq x y = true → x = y)
    (p : α → Bool) : (reuse eq xs).all p = xs.all p := by
  have hiff : (reuse eq xs).all p = true ↔ xs.all p = true := by
    simp only [List.all_eq_true]
    constructor
    · intro h x m
      exact h x ((reuse_mem_iff sound).mpr m)
    · intro h x m
      exact h x ((reuse_mem_iff sound).mp m)
  cases h₁ : (reuse eq xs).all p <;> cases h₂ : xs.all p <;> simp [h₁, h₂] at hiff ⊢

theorem hit_reuseNext_iff {α : Type _} {eq : α → α → Bool}
    {next : α → Option (List α)} {d : Nat} {x : α}
    (sound : ∀ {x y}, eq x y = true → x = y) :
    Hit (reuseNext eq next) d x ↔ Hit next d x := by
  induction d generalizing x with
  | zero => constructor <;> intro h <;> cases h
  | succ d ih =>
    constructor
    · intro h
      cases h with
      | stop e =>
        cases q : next x with
        | none => exact .stop q
        | some ys =>
          rw [reuseNext, q] at e
          contradiction
      | step e m w =>
        cases q : next x with
        | none =>
          rw [reuseNext, q] at e
          contradiction
        | some zs =>
          rw [reuseNext, q] at e
          cases e
          exact .step q ((reuse_mem_iff sound).mp m) ((ih).mp w)
    · intro h
      cases h with
      | stop e => exact .stop (by simp [reuseNext, e])
      | step e m w =>
        refine .step ?_ ((reuse_mem_iff sound).mpr m) ((ih).mpr w)
        simp [reuseNext, e]

theorem check_reuseNext_eq (sound : ∀ {x y}, eq x y = true → x = y) :
    check (reuseNext eq next) d x = check next d x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    cases q : next x with
    | none => simp [check, reuseNext, q]
    | some ys =>
      simp only [check, reuseNext, q, Option.map_some]
      calc
        (reuse eq ys).all (fun y => check (reuseNext eq next) d y) =
            ys.all (fun y => check (reuseNext eq next) d y) :=
          all_reuse_eq sound _
        _ = ys.all (fun y => check next d y) := by
          congr 1
          funext y
          exact ih

theorem explore_reuse_layer (sound : ∀ {x y}, eq x y = true → x = y) :
    explore next d (reuse eq xs) = explore next d xs := by
  have hy : explore next d (reuse eq xs) = .yes ↔ explore next d xs = .yes := by
    rw [exploreYes, exploreYes]
    constructor
    · rintro ⟨x,m,h⟩
      exact ⟨x, (reuse_mem_iff (eq := eq) (xs := xs) (z := x) sound).mp m, h⟩
    · rintro ⟨x,m,h⟩
      exact ⟨x, (reuse_mem_iff (eq := eq) (xs := xs) (z := x) sound).mpr m, h⟩
  have hn : explore next d (reuse eq xs) = .no ↔ explore next d xs = .no := by
    rw [exploreNo, exploreNo]
    constructor
    · intro h x m
      exact h x ((reuse_mem_iff (eq := eq) (xs := xs) (z := x) sound).mpr m)
    · intro h x m
      exact h x ((reuse_mem_iff (eq := eq) (xs := xs) (z := x) sound).mp m)
  cases a : explore next d (reuse eq xs) <;>
    cases b : explore next d xs <;> simp_all

theorem explore_reuse (sound : ∀ {x y}, eq x y = true → x = y) :
    explore (reuseNext eq next) d (reuse eq xs) = explore next d xs := by
  have hy : explore (reuseNext eq next) d (reuse eq xs) = .yes ↔
      explore next d xs = .yes := by
    rw [exploreYes, exploreYes]
    constructor
    · rintro ⟨x,m,h⟩
      exact ⟨x, (reuse_mem_iff (eq := eq) (xs := xs) (z := x) sound).mp m,
        (hit_reuseNext_iff (eq := eq) (next := next) (d := d) (x := x) sound).mp h⟩
    · rintro ⟨x,m,h⟩
      exact ⟨x, (reuse_mem_iff (eq := eq) (xs := xs) (z := x) sound).mpr m,
        (hit_reuseNext_iff (eq := eq) (next := next) (d := d) (x := x) sound).mpr h⟩
  have hn : explore (reuseNext eq next) d (reuse eq xs) = .no ↔
      explore next d xs = .no := by
    rw [exploreNo, exploreNo]
    constructor
    · intro h x m
      have hx := h x ((reuse_mem_iff (eq := eq) (xs := xs) (z := x) sound).mpr m)
      rw [check_reuseNext_eq sound] at hx
      exact hx
    · intro h x m
      rw [check_reuseNext_eq sound]
      exact h x ((reuse_mem_iff (eq := eq) (xs := xs) (z := x) sound).mp m)
  cases a : explore (reuseNext eq next) d (reuse eq xs) <;>
    cases b : explore next d xs <;> simp_all

def duplicatePosition : Position :=
  ([], [post 0 (token 1)])

def changedPostPosition : Position :=
  ([], [post 0 (token 2)])

def redirectPosition : Position :=
  ([], [replay [] 0 (fun x => x) 1])

theorem comparisonControls :
    samePosition duplicatePosition duplicatePosition = true ∧
    samePosition duplicatePosition changedPostPosition = false ∧
    samePosition redirectPosition redirectPosition = false := by
  decide

theorem reuseDuplicate :
    reuse samePosition [duplicatePosition, duplicatePosition] = [duplicatePosition] := by
  rfl

theorem positionReuseSound :
    explore next d (reuse samePosition xs) = explore next d xs :=
  explore_reuse_layer samePosition_eq

theorem positionReuseEveryStep :
    explore (reuseNext samePosition next) d (reuse samePosition xs) =
      explore next d xs :=
  explore_reuse samePosition_eq

end FrontierResearch.Contact.Trial
