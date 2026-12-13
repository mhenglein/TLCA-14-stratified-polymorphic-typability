import FrontierResearch.Prune
namespace FrontierResearch.Ty

def sub (σ : Nat → Ty) : Ty → Ty
  | .atom x => σ x
  | .ref i => .ref i
  | .arr a b => .arr (a.sub σ) (b.sub σ)
  | .all b => .all (b.sub σ)

def put (σ : Nat → Ty) (x : Nat) (u : Ty) (y : Nat) := if x = y then u else σ y

theorem subId (a : Ty) : a.sub atom = a := by
  induction a <;> simp_all [sub]

theorem freshPut {a : Ty} (h : a.ok (.fresh x)) : a.sub (put σ x u) = a.sub σ := by
  induction a with
  | atom i => simp [sub,put,show x ≠ i from h]
  | ref => rfl
  | arr _ _ l r => rw [sub,sub,l h.1,r h.2]
  | all _ p => exact congrArg Ty.all (p h)

theorem pruneGen (a : Ty) (h : s i = some j) :
    prune n s (a.close x i) = (prune n s a).close (x+1) j := by
  induction a generalizing s i j with
  | atom k => by_cases e : x = k <;> simp [close,e,prune,h,SlotVal]
  | ref k => cases e : s k <;> simp [prune,e,SlotVal,close]
  | arr _ _ l r => rw [close,prune,prune,close,l h,r h]
  | all a p =>
    have z : live n (a.close x (i+1)) = live n a := by
      simp only [live,innerClose a (Nat.zero_lt_succ _)]
    rw [close,prune,prune,z]
    split
    · exact congrArg Ty.all (p (i := i+1) (j := j+1) (s := liftSlots s) (by simp [liftSlots,h]))
    · exact p (i := i+1) (s := dropSlot s) h

theorem pruneDrop (a : Ty) (h : s i = none) :
    prune n s (a.close x i) = (prune n s a).sub (put atom (x+1) (.atom 0)) := by
  induction a generalizing s i with
  | atom k => by_cases e : x = k <;> simp [close,e,prune,h,SlotVal,sub,put]
  | ref k => cases e : s k <;> simp [prune,e,SlotVal,close,sub,put]
  | arr _ _ l r => rw [close,prune,prune,sub,l h,r h]
  | all a p =>
    have z : live n (a.close x (i+1)) = live n a := by
      simp only [live,innerClose a (Nat.zero_lt_succ _)]
    rw [close,prune,prune,z]
    split
    · exact congrArg Ty.all (p (i := i+1) (s := liftSlots s) (by simp [liftSlots,h]))
    · exact p (i := i+1) (s := dropSlot s) h

def Proper (n : Nat) (σ : Nat → Ty) := ∀ x, Closed (σ x) ∧ Trim n (σ x)

theorem Proper.put (h : Proper n σ) (c : Closed u) (b : Trim n u) :
    Proper n (Ty.put σ x u) := by
  intro y
  unfold Ty.put
  split
  · exact ⟨c,b⟩
  · exact h y

theorem properAtom : Proper n atom := fun _ => ⟨True.intro,True.intro⟩

theorem subScope {a : Ty} (h : a.ok (.scope d)) (f : Proper n σ) : (a.sub σ).ok (.scope d) := by
  induction a generalizing d with
  | atom i => exact weaken (f i).1 (Nat.zero_le _)
  | ref => exact h
  | arr _ _ l r => exact ⟨l h.1, r h.2⟩
  | all _ p => exact p (d := d+1) h

theorem subLevel (a : Ty) (f : Proper n σ) : (a.sub σ).level i = a.level i := by
  induction a generalizing i with
  | atom j => exact (unchanged (weaken (f j).1 (Nat.zero_le i)) (u := .atom 0)).2
  | ref => rfl
  | arr _ _ l r => rw [sub,level,level,l,r]
  | all _ p => exact p (i := i+1)

theorem subTrim (h : Trim n a) (f : Proper n σ) : Trim n (a.sub σ) := by
  induction a with
  | atom i => exact (f i).2
  | ref => trivial
  | arr _ _ l r => exact ⟨l h.1,r h.2⟩
  | all a p =>
    refine ⟨?_,p h.2⟩
    rw [subLevel _ f]
    exact h.1

theorem subOpen (a : Ty) (f : Proper n σ) :
    (openAt u i a).sub σ = openAt (u.sub σ) i (a.sub σ) := by
  induction a generalizing i with
  | atom j => exact (unchanged (weaken (f j).1 (Nat.zero_le i))).1.symm
  | ref j => by_cases e : i = j <;> simp [openAt,e,sub]
  | arr _ _ l r => rw [openAt,sub,sub,openAt,l,r]
  | all _ p => exact congrArg Ty.all (p (i := i+1))

theorem subGen {a : Ty} (h : (a.sub σ).ok (.fresh y)) :
    (a.sub (put σ x (.atom y))).close y i = (a.close x i).sub σ := by
  induction a generalizing i with
  | atom k =>
    by_cases e : x = k
    · simp [sub,put,e,close]
    · simp [sub,put,e,close,noClose (show (σ k).ok (.fresh y) from h)]
  | ref => rfl
  | arr _ _ l r => rw [sub,close,close,sub,l h.1,r h.2]
  | all _ p => exact congrArg Ty.all (p (i := i+1) h)

theorem betaClose {a : Ty} (h : a.ok (.scope d)) :
    openAt u d (a.close x d) = a.sub (put atom x u) := by
  induction a generalizing d with
  | atom i => by_cases e : x = i <;> simp [sub,put,e,close,openAt]
  | ref i => simp [sub,close,openAt,Nat.ne_of_gt (show i < d from h)]
  | arr _ _ l r => rw [close,openAt,sub,l h.1,r h.2]
  | all _ p => exact congrArg Ty.all (p (d := d+1) h)

def bound : Ty → Nat
  | .atom i => i+1
  | .ref _ => 0
  | .arr a b => max a.bound b.bound
  | .all a => a.bound

theorem freshAbove (a : Ty) (le : a.bound ≤ x) : a.ok (.fresh x) := by
  induction a with
  | atom i => exact Nat.ne_of_gt (show i < x from le)
  | ref => trivial
  | arr _ _ p q => rw [bound] at le; exact ⟨p (by omega), q (by omega)⟩
  | all _ p => exact p le

end FrontierResearch.Ty

namespace FrontierResearch
open Ty

theorem pickFresh (Γ : List Ty) : ∃ x, Clean (.fresh x) Γ := by
  have h : ∃ x, ∀ t ∈ Γ, t.bound ≤ x := by
    induction Γ with
    | nil => exact ⟨0,by simp⟩
    | cons b Γ p =>
      obtain ⟨k,r⟩ := p
      refine ⟨max b.bound k,fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | e
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (r _ e) (Nat.le_max_right _ _)
  obtain ⟨x,r⟩ := h
  exact ⟨x,fun t e => freshAbove t (r t e)⟩

theorem envPut (h : Clean (.fresh x) Γ) :
    Γ.map (sub (put σ x u)) = Γ.map (sub σ) := by
  exact List.map_congr_left (fun a ha => freshPut (h a ha))

end FrontierResearch
