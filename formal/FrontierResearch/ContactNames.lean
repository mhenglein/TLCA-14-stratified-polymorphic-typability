import FrontierResearch.FixedFlow

/-! Simultaneous replacement and renaming at a fixed interface. -/
namespace FrontierResearch.Contact
open Ty Fixed Batch

def apart (xs ys : List Nat) := ∀ k ∈ xs, k ∉ ys

def table (xs : List Nat) (σ : Nat → Ty) (k : Nat) :=
  if k ∈ xs then σ k else .atom k

theorem tableNil (σ : Nat → Ty) : table [] σ = atom := by
  funext i
  simp [table]

theorem tableCons (x : Nat) (xs : List Nat) (σ : Nat → Ty) :
    table (x :: xs) σ = put (table xs σ) x (σ x) := by
  funext i
  by_cases e : x = i
  · subst i; simp [table,put]
  · simp [table,put,e,Ne.symm e]

theorem tableProper (p : ∀ i ∈ xs, Closed (σ i) ∧ Trim n (σ i)) :
    Proper n (table xs σ) := by
  intro i
  unfold table
  split
  · exact p _ ‹_›
  · exact ⟨True.intro,True.intro⟩

theorem tableClosed (p : ∀ i ∈ xs, Closed (σ i)) (a : Ty) (c : Closed a) :
    Closed (a.sub (table xs σ)) := by
  suffices ∀ (a : Ty) (d : Nat), a.ok (.scope d) → (a.sub (table xs σ)).ok (.scope d) from this a 0 c
  intro b d cb
  induction b generalizing d with
  | atom i =>
    rw [sub,table]
    split
    · exact weaken (p i ‹_›) (Nat.zero_le _)
    · trivial
  | ref => exact cb
  | arr _ _ l r => exact ⟨l _ cb.1,r _ cb.2⟩
  | all _ ih => exact ih _ cb

theorem inert (f : Away xs a) : a.sub (table xs σ) = a := by
  induction xs with
  | nil => rw [tableNil,subId]
  | cons i xs ih =>
    rw [tableCons,freshPut (freshOfZero (Nat.le_of_eq (f i List.mem_cons_self)))]
    exact ih (fun _ h => f _ (List.mem_cons_of_mem _ h))

theorem combine (a : Ty) (h : Away xs (σ i)) :
    (replace i (σ i) a).sub (table xs σ) = a.sub (table (i :: xs) σ) := by
  induction a with
  | atom k =>
    by_cases m : i = k
    · subst k
      rw [replaceHit,inert h,sub,table,if_pos List.mem_cons_self]
    · simp [replace,sub,put,table,m,Ne.symm m]
  | ref => rfl
  | arr _ _ l r => exact (congr (congrArg Ty.arr l) r : Ty.arr _ _ = Ty.arr _ _)
  | all _ ih => exact congrArg Ty.all ih

/-- It is essential that a previous redirect cannot be modified by a
later one. Under this hypothesis the order of the batch is immaterial. -/
theorem simultaneous (a : Ty) (p : Protected xs σ) :
    supply xs σ a = a.sub (table xs σ) := by
  induction xs generalizing a with
  | nil => rw [tableNil,supply,subId]
  | cons i xs ih =>
    rw [supply,ih _ (fun _ h _ m => p _ (List.mem_cons_of_mem _ h) _ (List.mem_cons_of_mem _ m))]
    exact combine a (fun _ h => p i List.mem_cons_self _ (List.mem_cons_of_mem _ h))

theorem nameChange (c : Closed a) (f : depth j a = 0) :
    bindKey j (replace i (.atom j) a) = bindKey i a := by
  have cb : Closed (replace i (.atom j) a) := replaceScope c True.intro
  have eq : a.close i 0 = (replace i (.atom j) a).close j 0 := by
    refine (compareKeys c cb).mpr ⟨?_,rfl⟩
    by_cases e : j = i
    · subst j; rw [ownClose]; exact Nat.le_refl _
    · rw [depthClose _ e,f]; exact Nat.le_refl _
  have dep : depth i a = depth j (replace i (.atom j) a) := by
    rw [← levelClose (d := 0) cb,← eq,levelClose c]
  rw [bindKey,bindKey,← dep,← eq]
  split
  · exact replaceMiss (Nat.le_of_eq ‹_›)
  · rfl

theorem packNames (xs : List Nat) (a : Ty) (f : Nat → Nat) (d : xs.Nodup)
    (c : Closed a) (u : (xs.map f).Nodup) (sep : apart xs (xs.map f))
    (fresh : Away (xs.map f) a) :
    pack (xs.map f) (a.sub (table xs (atom ∘ f))) = pack xs a := by
  have ok : Protected xs (atom ∘ f) := by
    intro i hi j hj
    have ne : j ≠ f i := fun e => sep j hj (e.symm ▸ List.mem_map_of_mem hi)
    exact if_neg ne
  rw [← simultaneous _ ok]
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons] at u sep fresh ⊢
    obtain ⟨ne,d⟩ := List.nodup_cons.mp d
    obtain ⟨nm,u⟩ := List.nodup_cons.mp u
    have ap : apart xs (xs.map f) := fun _ m h =>
      sep _ (List.mem_cons_of_mem _ m) (List.mem_cons_of_mem _ h)
    have old : i ∉ xs.map f :=
      fun h => sep _ List.mem_cons_self (List.mem_cons_of_mem _ h)
    have fa : Away xs (.atom (f i)) := fun j m =>
      if_neg (show j ≠ f i from fun e => sep j (List.mem_cons_of_mem _ m)
        (by rw [e]; exact List.mem_cons_self))
    have fr : Away (xs.map f) (replace i (.atom (f i)) a) := by
      intro k m
      have kf : k ≠ f i := by intro e; subst k; contradiction
      have ki : i ≠ k := by intro e; subst k; contradiction
      rw [depthReplace _ ki (show depth k (.atom (f i)) = 0 from if_neg kf)]
      exact fresh _ (List.mem_cons_of_mem _ m)
    have ok' : Protected xs (atom ∘ f) :=
      fun _ m _ h => ok _ (List.mem_cons_of_mem _ m) _ (List.mem_cons_of_mem _ h)
    have cc : Closed (replace i (.atom (f i)) a) := replaceScope c True.intro
    rw [supply,Function.comp_apply,pack,ih _ d cc u ap fr ok',← packReplace _ ne fa,pack]
    apply nameChange (packClosed _ c)
    have h : f i ∉ xs := fun m => sep _ (List.mem_cons_of_mem _ m) List.mem_cons_self
    rw [depthPack _ h]
    exact fresh _ List.mem_cons_self

theorem viewNames (xs : List Nat) (a : Ty) (f g : Nat → Nat)
    (e : ∀ i ∈ xs, g i = f i) :
    (view xs a).sub (atom ∘ g) = view (xs.map f) (a.sub (atom ∘ g)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons i xs ih =>
    rw [view,List.map_cons,view,ih _ (fun _ m => e _ (List.mem_cons_of_mem _ m))]
    congr 1
    cases a with
    | all b =>
      have pr : Proper 0 (atom ∘ g) := fun _ => ⟨True.intro,True.intro⟩
      rw [look,subOpen b pr,sub,sub,look,Function.comp_apply,e _ List.mem_cons_self]
    | _ => rfl

theorem align (xs : List Nat) (f : Nat → Nat) (fr : Away xs a) :
    (view xs a).sub (table xs (atom ∘ f)) = view (xs.map f) a := by
  let g := fun i => if i ∈ xs then f i else i
  have h : table xs (atom ∘ f) = atom ∘ g := by
    funext i
    by_cases e : i ∈ xs <;> simp [table,g,e]
  rw [h,viewNames xs a f g (fun _ m => if_pos m),← h,inert fr]

theorem throughKey (a : Ty) (fix : σ i = .atom i)
    (avoids : ∀ j, i ≠ j → depth i (σ j) = 0) :
    depth i (a.sub σ) = depth i a ∧ (a.close i d).sub σ = (a.sub σ).close i d := by
  induction a generalizing d with
  | atom j =>
    by_cases e : i = j
    · subst j
      simp [sub,fix,close]
    · simp [sub,close,e,depth,avoids j e,noClose (freshOfZero (Nat.le_of_eq (avoids j e)))]
  | ref => exact ⟨rfl,rfl⟩
  | arr a b l r =>
    simp only [sub,close,depth,(l (d := d)).1,(l (d := d)).2,(r (d := d)).1,(r (d := d)).2]
    exact ⟨True.intro,True.intro⟩
  | all a ih => exact ⟨(ih (d := d+1)).1,congrArg Ty.all (ih (d := d+1)).2⟩

/-- Copying through a private call. No substitute may mention a name
belonging to that inner call. The substitution itself can be arbitrary. -/
theorem passUnder (a : Ty) (sep : apart ys xs) (fr : ∀ j ∈ xs, Away ys (σ j)) :
    (pack ys a).sub (table xs σ) = pack ys (a.sub (table xs σ)) := by
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    specialize ih (fun _ m => sep _ (List.mem_cons_of_mem _ m))
      (fun _ h _ m => fr _ h _ (List.mem_cons_of_mem _ m))
    have fix : table xs σ i = .atom i := if_neg (sep _ List.mem_cons_self)
    have h : ∀ j, i ≠ j → depth i (table xs σ j) = 0 := by
      intro j ne
      rw [table]
      split
      · exact fr _ ‹_› _ List.mem_cons_self
      · exact if_neg ne
    obtain ⟨dg,cg⟩ := throughKey (d := 0) (pack ys a) fix h
    rw [pack,pack,bindKey,bindKey,← ih,dg]
    split
    · rfl
    · exact congrArg Ty.all cg

end FrontierResearch.Contact
