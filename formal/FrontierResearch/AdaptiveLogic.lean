import FrontierResearch.AdaptiveExact

namespace FrontierResearch.Adaptive
open Term Monadic Column

/-- The same marked context with any number of unmarked holes.
Marks on the rest of the tree can be chosen arbitrarily. -/
inductive Probe (x y : Term) : Tree Bool → Tree Bool → Prop where
  | hole : Probe x y (mark x 0) (mark y 0)
  | var : Probe x y (.var z i) (.var z i)
  | lam : Probe x y t u → Probe x y (.lam z t) (.lam z u)
  | app : Probe x y f g → Probe x y t u → Probe x y (.app z f t) (.app z g u)

theorem transport {s : Tree Bool → α} (c : Scoped 0 x) (d : Scoped 0 y)
    (e : s (mark x 0) = s (mark y 0)) (p : Probe x y t u) : Match s t u := by
  induction p with
  | hole => exact .piece (by rwa [markTerm]) (by rwa [markTerm]) e
  | var => exact .same
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r

def Probes (qs : List (Tree Bool → Prop)) (x y : Term) :=
  ∀ a b, Probe x y a b → ∀ q ∈ qs, q a ↔ q b

/-- At a selector, allow the given readout and every answer to
the fixed questions in every marked context at once. -/
def Rich (read : Term → α) (qs : List (Tree Bool → Prop)) : Term → Term → Prop
  | .app l x, .app m y => l = m ∧
      (x = y ∨ (Selector x ∧ Selector y ∧ read x = read y ∧ Probes qs x y))
  | s,t => s = t

theorem refineGame (d : SameGame n p s t) (h : ∀ x y, p x y → q x y) : SameGame n q s t := by
  obtain ⟨r,b⟩ := d
  exact ⟨r,b.start,b.uniqueRight,b.uniqueLeft,b.shape,fun _ _ e => h _ _ (b.view e),
    b.leave,b.forward,b.backward⟩

theorem rich (pos : 2 ≤ n) {α : Type} (size : Small α) (read : Term → α)
    {qs : List (Tree Bool → Prop)} (ok : ∀ q ∈ qs, Query q) :
    ∃ t u, Scoped 0 t ∧ Scoped 0 u ∧ SameGame n (Rich read qs) t u ∧
      ¬ Typable n t ∧ Typable n u := by
  obtain ⟨_,b,s,k⟩ := together ok
  obtain ⟨t,u,c,d,e,l,r⟩ := missed pos (product size b) (fun x => (read x,s (mark x 0)))
  refine ⟨_,_,c,d,refineGame e ?_,l,r⟩
  intro a z v
  cases a <;> cases z <;> try exact v
  obtain ⟨h,w | ⟨x,y,g⟩⟩ := v
  · exact ⟨h,.inl w⟩
  · exact ⟨h,.inr ⟨x,y,congrArg Prod.fst g,fun _ _ p =>
      k (transport x.1 y.1 (congrArg Prod.snd g) p)⟩⟩

/-- Reading the final index exactly on the given shape removes
the information loss. This simply recovers the term. -/
def last : Term → Nat
  | .var i => i
  | .lam t => last t
  | .app _ _ => 0

theorem value (k i : Nat) : last (wrap k (.var i)) = i := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ih

theorem exactRead (d : SameGame n (View last) s t) : s = t := by
  obtain ⟨_,r⟩ := d
  have v := r.view r.start
  have h := r.shape r.start
  cases s <;> cases t <;> try exact v
  obtain ⟨rfl,e | ⟨⟨_,k,i,rfl⟩,⟨_,j,l,rfl⟩,e⟩⟩ := v
  · rw [e]
  · rw [value,value] at e
    have size (a b : Term) (p : Silent.Shape a b) : arity a = arity b := by
      induction a generalizing b with
      | var | app => cases b <;> first | rfl | contradiction
      | lam _ ih =>
        cases b with
        | lam u => exact congrArg Nat.succ (ih u p)
        | var | app => contradiction
    have z := size _ _ h.2
    rw [height,height] at z
    rw [z,e]

end FrontierResearch.Adaptive
