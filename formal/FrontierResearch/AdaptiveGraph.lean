import FrontierResearch.AdaptiveEdit

namespace FrontierResearch.Adaptive
open Term Blot Redirect Column

inductive Action where
  | erase (p : Plan)
  | exchange
  | change
  | root (k : Nat) (v : Term)

/-- The last label additionally reports the chosen length and copied
input when the intervention is at the root. -/
inductive Move (n : Nat) : Term → Action → Term → Prop where
  | erase : Edit 0 p t u → Move n t (.erase p) u
  | exchange : SwapStep n t u → Move n t .exchange u
  | change : Step n t u → Move n t .change u
  | root : n ≤ k+1 → k+1 ≤ arity x.shift → Take 1 0 id (b.ren (liftIndex Nat.succ)) v →
      Put k 0 1 v (b.ren (liftIndex Nat.succ)) r →
      Move n (.app (.lam b) x) (.root k v) (.app (.lam r) x.shift)

/-- Either the original selector survives or both states are the very
same erasure. The common-erasure condition keeps all joins of paths. -/
inductive Track (f x y : Term) : Term → Term → Prop where
  | live : Thin 0 f l → Track f x y (.app l x) (.app l y)
  | lost : Thin 0 (.app f x) t → Thin 0 (.app f y) t → Track f x y t t

theorem reverse (e : Track f x y s t) : Track f y x t s := by
  cases e with
  | live l => exact .live l
  | lost h b => exact .lost b h

theorem rigid (e : Thin d s t) (c : Scoped d t) : s = t := by
  induction e with
  | hole l => exact (Nat.not_lt_of_ge l c).elim
  | var => rfl
  | lam _ ih => exact congrArg Term.lam (ih c)
  | app _ _ l r => rw [l c.1,r c.2]

theorem unique (c : Scoped 0 x) (e : Track f x y s t) (b : Track f x y s u) : t = u := by
  cases e with
  | live l =>
    cases b with
    | live => rfl
    | lost _ h => cases h with | app _ r => rw [rigid r c]
  | lost _ h =>
    cases b with
    | live => cases h with | app _ r => rw [rigid r c]
    | lost => rfl

theorem erased {i j : Fin h} (e : Track f (pick n i) (pick n j) s t) (b : Edit 0 p s u) :
    ∃ v, Edit 0 p t v ∧ Track f (pick n i) (pick n j) u v := by
  cases e with
  | lost g a => exact ⟨_,b,.lost (g.trans (erases b)) (a.trans (erases b))⟩
  | @live l a =>
    cases b with
    | keep => exact ⟨_,.keep,.live a⟩
    | cut o => exact ⟨_,.cut o,.lost (.hole o) (.hole o)⟩
    | app left right =>
      have m := a.trans (erases left)
      rw [chain] at right
      rw [chain n i,chain n j]
      rcases chainEdit _ _ (width n h - (j.val+1)) right with ⟨rfl,z⟩ | z
      · exact ⟨_,.app left z,.live m⟩
      · exact ⟨_,.app left z,.lost (.app m (erases right)) (.app m (erases z))⟩

structure Base (b x : Term) : Prop where
  left : Final (.lam b)
  right : Final x
  closed : Scoped 0 x
  same : Same ident 0 b
  other : ∀ k, x ≠ first k

theorem stable (g : Base b x) (e : Thin 0 (.app (.lam b) x) t)
    (s : Move n t a u) : Thin 0 (.app (.lam b) x) u := by
  have d := e.rename (ρ := Nat.succ) (by simp) (by simp)
  cases s with
  | erase p => exact e.trans (erases p)
  | exchange p => exact swapClosed g.left g.right g.same e p
  | change p => exact changeClosed g.left g.right g.same Nat.zero_lt_one d p
  | root l ar t p => exact changeClosed g.left g.right g.same Nat.zero_lt_one d (.root l ar t p)

theorem noSwap (g : Base b x) (e : Thin 0 (.lam b) f) (s : SwapStep n (.app f x) u) :
    False := by
  cases s with
  | root => exact g.other _ rfl
  | fn p => obtain ⟨_,_,r⟩ := swapSite p; exact normal g.left e r
  | arg p => obtain ⟨_,_,r⟩ := swapSite p; exact g.right r

theorem carry (g : Base b x) (len : arity x = arity y)
    (e : Thin 0 (.lam b) f) (s : Change n 0 (.app f x) u) :
    ∃ v, Change n 0 (.app f y) v ∧ Track (.lam b) x y u v := by
  cases s with
  | root le ar t p =>
    cases e with
    | lam h =>
      exact ⟨_,.root le (Nat.le_trans ar (Nat.le_of_eq len)) t p,
        .live (.lam (repeatBody t p h g.same Nat.zero_lt_one))⟩
  | fn p => obtain ⟨_,_,r⟩ := site p; exact (normal g.left e r).elim
  | arg p => obtain ⟨_,_,r⟩ := site p; exact (g.right r).elim

theorem follow {i j : Fin h} (g : Base b (pick n i)) (a : Base b (pick n j))
    (e : Track (.lam b) (pick n i) (pick n j) s t) (d : Move n s k u) :
    ∃ v, Move n t k v ∧ Track (.lam b) (pick n i) (pick n j) u v := by
  have len : arity (pick n i) = arity (pick n j) := by rw [chain n i,chain n j,height,height]
  have x : (pick n i).shift = pick n i := g.closed.keepRen (by simp)
  have y : (pick n j).shift = pick n j := a.closed.keepRen (by simp)
  have edit {p} (v : Edit 0 p s u) :
      ∃ w, Move n t (.erase p) w ∧ Track (.lam b) (pick n i) (pick n j) u w := by
    obtain ⟨_,l,m⟩ := erased e v
    exact ⟨_,.erase l,m⟩
  cases e with
  | lost f l => exact ⟨_,d,.lost (stable g f d) (stable a l d)⟩
  | @live f z =>
    cases d with
    | erase q => exact edit q
    | exchange q => exact (noSwap g z q).elim
    | change q =>
      change Change n 0 (.app f.shift (pick n i).shift) u at q
      rw [x] at q
      obtain ⟨w,r,l⟩ := carry g len (z.rename (ρ := Nat.succ) (by simp) (by simp)) q
      refine ⟨w,.change ?_,l⟩
      change Change n 0 (.app f.shift (pick n j).shift) w
      rwa [y]
    | root le ar take put =>
      rw [x] at ar ⊢
      cases z with
      | lam v =>
        have l := v.rename (ρ := liftIndex Nat.succ) (by
          intro i h; cases i with | zero => rfl | succ => omega) (by
          intro i h; cases i with | zero => omega | succ => exact Nat.succ_pos _)
        refine ⟨_,.root le ?_ take put,?_⟩
        · rw [y,← len]; exact ar
        · rw [y]; exact .live (.lam (repeatBody take put l g.same Nat.zero_lt_one))

end FrontierResearch.Adaptive
