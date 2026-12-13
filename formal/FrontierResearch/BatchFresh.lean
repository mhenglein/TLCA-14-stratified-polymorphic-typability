import FrontierResearch.BatchWeight

namespace FrontierResearch.Batch
open Ty Msg Reply

/-- Free the next key without changing any name mentioned by the board. -/
def reserve (k x : Nat) := if x < k then x else x+1
def free (k : Nat) (a : Ty) := a.sub (fun x => .atom (reserve k x))

theorem reserveNe : reserve k x ≠ k := by unfold reserve; split <;> omega

theorem reserveEq (h : i < k) : (reserve k x = i) ↔ x = i := by
  unfold reserve
  split <;> omega

theorem freeClosed (h : a.ok (.scope d)) : (free k a).ok (.scope d) := by
  apply subScope (n := 0) h
  exact fun _ => ⟨True.intro,True.intro⟩

theorem freeFresh (a : Ty) : (free k a).ok (.fresh k) := by
  induction a with
  | atom x => exact Ne.symm reserveNe
  | ref => trivial
  | arr _ _ l r => exact ⟨l,r⟩
  | all _ p => exact p

theorem freeWeight (a : Ty) : weight (free k a) = weight a := by
  induction a <;> simp_all [free,sub,weight]

theorem freeClose (a : Ty) (h : i < k) :
    free k (a.close i d) = (free k a).close i d := by
  induction a generalizing d with
  | atom j =>
    by_cases p : i = j
    · subst j; simp [free,sub,close,reserve,h]
    have ne : i ≠ reserve k j := fun z => p ((reserveEq h).mp z.symm).symm
    simp [free,sub,close,p,ne]
  | ref => rfl
  | arr _ _ l r =>
    simpa only [free,sub,close] using congr (congrArg Ty.arr (l (d := d))) (r (d := d))
  | all _ p => exact congrArg Ty.all (p (d := d+1))

theorem freeReplay (a : Ty) (h : i < k) :
    replace i (free k r) (free k a) = free k (replace i r a) := by
  induction a with
  | atom j =>
    by_cases p : i = j
    · subst j; simp [free,sub,replace,put,reserve,h]
    have ne : i ≠ reserve k j := fun z => p ((reserveEq h).mp z.symm).symm
    simp [free,sub,replace,put,p,ne]
  | ref => rfl
  | arr _ _ l r => simpa only [free,sub,replace] using congr (congrArg Ty.arr l) r
  | all _ p => exact congrArg Ty.all p

theorem freeDepth (a : Ty) (h : i < k) : depth i (free k a) = depth i a := by
  induction a with
  | atom j =>
    change (if i = reserve k j then 1 else 0) = if i = j then 1 else 0
    simp only [eq_comm (a := i),reserveEq h]
  | ref => rfl
  | arr _ _ l r => simpa only [free,sub,depth] using congr (congrArg forkCost l) r
  | all _ p => exact p

theorem freeHolds (h : Holds v m) (b : m.key < k) : Holds (free k ∘ v) m := by
  cases m with
  | probe i d x =>
    change depth i (free k (v x)) ≤ d
    rw [freeDepth _ (show i < k from b)]
    exact h
  | replay i x r y =>
    change replace i (free k (v r)) (free k (v x)) = free k (v y)
    rw [freeReplay _ (show i < k from b)]
    exact congrArg _ h
  | post x a =>
    change free k (v x) = _
    rw [show v x = read v a from h]
    cases a with
    | call => rfl
    | hideKey i a => exact congrArg Ty.all (freeClose (v a) b)
    | token i =>
      change Ty.atom (reserve k i) = .atom i
      rw [reserve,if_pos (show i < k from b)]

theorem freeCost : cost (free k ∘ v) s = cost v s := by
  have h : fee (free k ∘ v) = fee v := by
    funext m
    cases m with
    | post _ u => cases u <;> simp only [fee,Function.comp_apply,freeWeight]
    | _ => simp only [fee,Function.comp_apply,freeWeight]
  rw [cost,h]; rfl

end FrontierResearch.Batch
