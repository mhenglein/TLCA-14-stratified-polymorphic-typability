import FrontierResearch.ContactFuel

namespace FrontierResearch.Contact
open Ty Fixed Msg Reply

def Below (xs : List Nat) (k : Nat) := ∀ i ∈ xs, i < k
def Lower (s : Board) (k : Nat) := ∀ m ∈ s, Below (labels m) k

theorem sumBound {xs : List Nat} (m : i ∈ xs) : i ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp m with rfl | p
    · omega
    · exact Nat.le_trans (ih p) (Nat.le_add_left _ _)

theorem lowerBase (s : Board) : Lower s (base s) :=
  fun m p _ h => Nat.lt_add_one_of_le (sumBound (List.mem_flatMap.mpr ⟨m,p,h⟩))

theorem separate (lo : Below xs k) (n : Nat) : apart xs (lot n k) := by
  intro i m p
  exact Nat.not_le.mpr (lo _ m) (List.mem_range'_1.mp p).1

theorem apart.rev (h : apart xs ys) : apart ys xs := fun _ p q => h _ q p

def inc (k w i : Nat) := if i < k then i else i+w
def rise (k w : Nat) (a : Ty) := a.sub (atom ∘ inc k w)
def clear (n k : Nat) (v : Val) := rise k (blockLimit n) ∘ v

theorem properInc (n k w : Nat) : Proper n (atom ∘ inc k w) :=
  fun _ => ⟨True.intro,True.intro⟩

theorem clearProper (p : Proper n v) (k : Nat) : Proper n (clear n k v) :=
  fun i => ⟨subScope (p i).1 (properInc n _ _),subTrim (p i).2 (properInc n _ _)⟩

theorem riseMass (a : Ty) : mass (rise k w a) = mass a := by
  induction a <;> simp_all [rise,sub,mass]

theorem riseLeading (a : Ty) : (rise k w a).leading = a.leading := by
  induction a <;> simp_all [rise,sub,leading]

theorem lowSame (h : i < k) : inc k w j = i ↔ j = i := by
  unfold inc; split <;> omega

theorem riseDepth (a : Ty) (h : i < k) : depth i (rise k w a) = depth i a := by
  induction a with
  | atom j =>
    change (if i = inc k w j then 1 else 0) = if i = j then 1 else 0
    simp only [eq_comm (a := i),lowSame h]
  | ref => rfl
  | arr _ _ l r => simpa only [depth,sub,rise] using congr (congrArg forkCost l) r
  | all _ p => exact p

theorem riseAway (a : Ty) (n k : Nat) : Away (lot n k) (rise k (blockLimit n) a) := by
  intro i m
  obtain ⟨l,r⟩ := List.mem_range'_1.mp m
  apply depthFresh
  induction a with
  | atom j =>
    change i ≠ inc k (blockLimit n) j
    unfold inc; split <;> omega
  | ref => trivial
  | arr _ _ p q => exact ⟨p,q⟩
  | all _ p => exact p

theorem riseView (a : Ty) (h : Below js k) :
    view js (rise k w a) = rise k w (view js a) := by
  apply viewSub a (properInc 0 k w) _ (riseLeading _)
  intro i m; simp [inc,h i m]

theorem riseOpenings (h : Opens n a b j) :
    Opens n (rise k w a) (rise k w b) j := by
  induction h with
  | nil => exact .nil
  | @step u b _ _ l c t _ ih =>
    have f := properInc n k w
    have e : rise k w (openAt u 0 b) = openAt (rise k w u) 0 (rise k w b) := subOpen b f
    rw [e] at ih
    exact .step (by rw [subLevel _ f]; exact l) (subScope c f) (subTrim t f) ih

theorem riseReplay (a : Ty) (h : Below js k) :
    (rise k w a).sub (table js (rise k w ∘ r)) = rise k w (a.sub (table js r)) := by
  induction a with
  | atom j =>
    by_cases m : j ∈ js
    · simp [sub,table,rise,inc,h j m,m]
    · have ne : inc k w j ∉ js := by
        intro z
        have e : j = inc k w j := (lowSame (h _ z)).mp rfl
        exact m (e.symm ▸ z)
      simp [sub,table,rise,m,ne]
  | ref => rfl
  | arr _ _ l r => simpa only [sub,rise] using congr (congrArg Ty.arr l) r
  | all _ p => exact congrArg Ty.all p

theorem riseGood (t : Good n v m) (h : Below (labels m) k) : Good n (clear n k v) m := by
  have stay {a js} (l : Below js k) (e : Away js a) :
      Away js (rise k (blockLimit n) a) :=
    fun i p => (riseDepth _ (l _ p)).trans (e i p)
  cases m with
  | post x u =>
    cases u with
    | call js a b =>
      simp only [Good] at t
      refine ⟨t.1,stay h t.2.1,?_⟩
      simp only [clear,Function.comp_apply,riseView _ (show Below js k from h),t.2.2]; rfl
    | star =>
      simp only [Good,Holds,read,clear,Function.comp_apply] at t ⊢
      rw [t]; rfl
    | token i =>
      simp only [Good,Holds,read,clear,Function.comp_apply] at t ⊢
      rw [t]; simp [rise,sub,inc,h i List.mem_cons_self]
  | probe i d x =>
    simp only [Good,Holds,clear,Function.comp_apply,riseDepth _ (h i List.mem_cons_self)]
    exact t
  | transmit js x y =>
    simp only [Good] at t
    refine ⟨t.1,stay h t.2.1,?_⟩
    simp only [clear,Function.comp_apply,riseView _ (show Below js k from h),riseLeading]
    exact riseOpenings t.2.2
  | replay js x r y =>
    exact (riseReplay (r := v ∘ r) _ (show Below js k from h)).trans
      (congrArg (rise k (blockLimit n)) (show _ = v y from t))

theorem clearStrong (t : Strong n v s) (h : Lower s k) : Strong n (clear n k v) s :=
  fun _ m => riseGood (t _ m) (h _ m)

theorem clearCost (n k : Nat) : cost (clear n k v) s = cost v s := by
  have e : fee (clear n k v) = fee v := by
    funext m
    cases m with
    | post _ u => cases u <;> simp only [fee,clear,Function.comp_apply,riseMass]
    | _ => simp only [fee,clear,Function.comp_apply,riseMass]
  rw [cost,e]; rfl

end FrontierResearch.Contact
