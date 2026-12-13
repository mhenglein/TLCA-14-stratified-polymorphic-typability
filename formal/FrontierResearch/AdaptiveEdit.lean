import FrontierResearch.BlotLogic

namespace FrontierResearch.Adaptive
open Term Blot Column

/-- A complete erasure instruction. Keep and cut are distinct even
when the chosen free variable is the whole input. -/
inductive Plan where
  | keep
  | cut (i : Nat)
  | lam (p : Plan)
  | app (p q : Plan)

inductive Edit : Nat → Plan → Term → Term → Prop where
  | keep : Edit d .keep t t
  | cut : d ≤ i → Edit d (.cut i) t (.var i)
  | lam : Edit (d+1) p t u → Edit d (.lam p) (.lam t) (.lam u)
  | app : Edit d p f g → Edit d q t u → Edit d (.app p q) (.app f t) (.app g u)

theorem erases (h : Edit d p t u) : Thin d t u := by
  induction h with
  | keep => exact .refl _
  | cut l => exact .hole l
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r

theorem covers (h : Thin d t u) : ∃ p, Edit d p t u := by
  induction h with
  | var => exact ⟨_,.keep⟩
  | hole l => exact ⟨_,.cut l⟩
  | lam _ ih => obtain ⟨_,b⟩ := ih; exact ⟨_,.lam b⟩
  | app _ _ l r => obtain ⟨_,f⟩ := l; obtain ⟨_,x⟩ := r; exact ⟨_,.app f x⟩

/-- An edit of a chain with one final variable either keeps the
whole chain or gives exactly the same output for every final index. -/
theorem chainEdit (k i j : Nat) (e : Edit d p (wrap k (.var i)) u) :
    (u = wrap k (.var i) ∧ Edit d p (wrap k (.var j)) (wrap k (.var j))) ∨
    Edit d p (wrap k (.var j)) u := by
  induction k generalizing d p u with
  | zero =>
    rw [wrap] at e ⊢
    cases e with
    | keep => exact .inl ⟨rfl,.keep⟩
    | cut l => exact .inr (.cut l)
  | succ k ih =>
    simp only [wrap] at e ⊢
    cases e with
    | keep => exact .inl ⟨rfl,.keep⟩
    | cut l => exact .inr (.cut l)
    | lam h =>
      rcases ih h with ⟨rfl,z⟩ | z
      · exact .inl ⟨rfl,.lam z⟩
      · exact .inr (.lam z)

theorem count (k i : Nat) : delay i k = wrap k (.var (i+k)) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [delay,ih,wrap,show i+1+k = i+(k+1) by omega]

theorem stack (r k : Nat) (t : Term) : wrap r (wrap k t) = wrap (k+r) t := by
  induction r with
  | zero => rfl
  | succ r ih => rw [wrap,ih]; rfl

theorem chain (n : Nat) (i : Fin h) :
    pick n i = wrap (width n h) (.var (width n h - (i.val+1))) := by
  have l : i.val < width n h := by unfold width; omega
  rw [pick,first,count,Nat.zero_add,← wrap,stack]
  congr 1; omega

theorem sameShape (k i j : Nat) : Silent.Shape (wrap k (.var i)) (wrap k (.var j)) := by
  induction k with
  | zero => trivial
  | succ _ ih => exact ih

theorem height (k i : Nat) : arity (wrap k (.var i)) = k := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [wrap,arity,ih]

theorem noFirst (n : Nat) (i : Fin h) (k : Nat) : pick n i.succ ≠ first k := by
  have l : i.succ.val < width n (h+1) := by unfold width; omega
  intro e
  have len := congrArg arity e
  rw [chain,first,count,Nat.zero_add,← wrap,height,height] at len
  rw [chain,first,count,Nat.zero_add,← wrap,len] at e
  have idx (b a r : Nat) (z : wrap r (.var b) = wrap r (.var a)) : b = a := by
    induction r with
    | zero => exact Term.var.inj z
    | succ _ ih => exact ih (Term.lam.inj z)
  have := idx _ _ _ e
  simp only [Fin.val_succ] at this l len
  have positive : 0 < i.succ.val := Nat.succ_pos _
  omega

end FrontierResearch.Adaptive
