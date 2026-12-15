import FrontierResearch.CrossingDelay

namespace FrontierResearch.ScopePath
open Ty Term

/-- Free-atom depth after k right arrows. Skip intervening quantifiers. -/
def tailDepth (x : Nat) : Nat → Ty → Nat
  | 0, a => depth x a
  | k+1, .arr _ b => tailDepth x k b
  | k+1, .all a => tailDepth x (k+1) a
  | _+1, _ => 0

theorem tailClose (a : Ty) (ne : x ≠ y) :
    tailDepth x j (a.close y d) = tailDepth x j a := by
  induction a generalizing j d with
  | atom z =>
    cases j with
    | zero => simp only [tailDepth]; exact depthClose _ ne
    | succ => simp only [close]; split <;> rfl
  | ref => rfl
  | arr _ _ _ ih =>
    cases j with
    | zero => simp only [tailDepth]; exact depthClose _ ne
    | succ => exact ih
  | all _ ih =>
    cases j with
    | zero => simp only [tailDepth]; exact depthClose _ ne
    | succ => exact ih

theorem tailOpen (a : Ty) :
    tailDepth x j a ≤ tailDepth x j (openAt u d a) := by
  induction a generalizing j d with
  | atom => exact Nat.le_refl _
  | ref =>
    cases j with
    | zero => simp only [tailDepth]; exact depthOpen _
    | succ => exact Nat.zero_le _
  | arr _ _ _ ih =>
    cases j with
    | zero => simp only [tailDepth]; exact depthOpen _
    | succ => exact ih
  | all _ ih =>
    cases j with
    | zero => simp only [tailDepth]; exact depthOpen _
    | succ => exact ih

theorem tailFixed (a : Ty) (len : j ≤ a.rightLen) (l : a.level d ≤ j) :
    tailDepth x j (openAt u d a) = tailDepth x j a := by
  induction a generalizing j d with
  | atom | ref =>
    have z : j = 0 := Nat.eq_zero_of_le_zero len
    rw [noHit _ _ (by omega)]
  | arr _ _ _ ih =>
    cases j with
    | zero => rw [noHit _ _ (by omega)]
    | succ j =>
      apply ih (Nat.le_of_succ_le_succ len)
      simp only [level,forkCost] at l
      split at l <;> omega
  | all _ ih =>
    cases j with
    | zero => rw [noHit _ _ (by omega)]
    | succ => exact ih len l

theorem carries (s : Delay i k t) (h : Deriv n Γ t b)
    (e : Γ[i]? = some a) (hx : depth x a ≠ 0) : tailDepth x k b ≠ 0 := by
  induction h generalizing i k with
  | var f => cases s; rw [f] at e; cases e; simpa only [tailDepth] using hx
  | app => cases s
  | lam _ _ ih =>
    cases s with
    | later r => exact ih r (by exact e)
  | @gen y Γ _ b f _ ih =>
    have ne : x ≠ y := by
      intro eq
      subst y
      exact hx (depthFresh (f _ (List.mem_of_getElem? e)))
    have z := ih s e
    cases k with
    | zero => simpa only [tailDepth,depth,depthClose _ ne] using z
    | succ k =>
      change tailDepth x (k+1) (b.close y 0) ≠ 0
      rwa [tailClose _ ne]
  | @inst _ _ b u _ _ _ ih =>
    have z : tailDepth x k b ≠ 0 := by
      have r := ih s e
      cases k <;> simpa only [tailDepth,depth] using r
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero z) (tailOpen b))

theorem inClose (a : Ty) (ne : x ≠ y) :
    depth x (a.close y d).input = depth x a.input := by
  induction a generalizing d with
  | all _ ih => exact ih
  | arr => exact depthClose _ ne
  | ref => rfl
  | atom z => simp only [close,input]; split <;> simp_all [input,depth]

theorem freshInput (a : Ty) : depth x (a.close x d).input = 0 := by
  induction a generalizing d with
  | all _ ih => exact ih
  | arr => exact ownClose _
  | ref => rfl
  | atom z => simp only [close]; split <;> simp_all [input,depth]

theorem present (p : Reduced n Γ (first s) b q) (h : depth x b.input ≠ 0) :
    tailDepth x (s+1) b ≠ 0 := by
  obtain ⟨_,_,_,_,core,o,g,-⟩ := p.decompose
  cases core with
  | @lam a _ _ _ _ _ _ w =>
    cases o
    clear p
    induction g with
    | nil =>
      have z := carries (a := a) (delaySpec 0 s) w.forget rfl (show depth x a ≠ 0 from h)
      simpa only [tailDepth] using z
    | @step y _ _ _ _ _ ih =>
      change depth x (Ty.close y 0 _).input ≠ 0 at h
      have ne : x ≠ y := by
        intro eq
        subst y
        exact h (freshInput _)
      rw [inClose _ ne] at h
      rw [tailDepth,tailClose _ ne]
      exact ih h

theorem absent (a : Ty) (h : depth x a = 0) : a.ok (.fresh x) := by
  induction a with
  | atom y => exact fun e => by simp [depth,e] at h
  | ref => trivial
  | all _ ih => exact ih h
  | arr _ _ l r =>
    simp only [depth,forkCost] at h
    split at h <;> exact ⟨l (by omega),r (by omega)⟩

theorem noTail (a : Ty) (h : a.ok (.fresh x)) : tailDepth x k a = 0 := by
  induction a generalizing k with
  | atom | ref => cases k <;> first | rfl | exact depthFresh h
  | arr _ _ _ ih =>
    cases k with
    | zero => exact depthFresh h
    | succ => exact ih h.2
  | all _ ih =>
    cases k with
    | zero => exact depthFresh h
    | succ => exact ih h

end FrontierResearch.ScopePath
