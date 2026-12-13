import FrontierResearch.BlotRows
import FrontierResearch.MonadicPoint

namespace FrontierResearch.Blot
open Term Monadic

/-- The right child of a root application need not be closed.
Neither operand has binding edges across this cut. -/
def Summary (q : Tree α → Prop) :=
  ∃ β : Type, Small β ∧ ∃ s : Tree α → β,
    ∀ z f x y, s x = s y → (q (.app z f x) ↔ q (.app z f y))

theorem project {s : Tree (α × Bool) → β} {q : Tree (α × Bool) → Prop}
    (keep : ∀ z f x y, s x = s y → (q (.app z f x) ↔ q (.app z f y)))
    (z : α) (f x y : Tree α) (e : possible s x = possible s y)
    (p : ∃ t, dropBit t = Tree.app z f x ∧ q t) : ∃ t, dropBit t = Tree.app z f y ∧ q t := by
  obtain ⟨t,b,r⟩ := p
  cases t with
  | var | lam => cases b
  | app a u v =>
    simp only [dropBit,Tree.app.injEq] at b
    have h : possible s x (s v) := ⟨v,b.2.2,rfl⟩
    rw [e] at h
    obtain ⟨w,d,g⟩ := h
    exact ⟨.app a u w,by simp only [dropBit,b.1,b.2.1,d],(keep _ _ _ _ g.symm).mp r⟩

theorem summary {q : Tree α → Prop} (p : Query q) (a : Small α) : Summary q := by
  induction p with
  | root _ => exact ⟨_,a,Tree.root,fun _ _ _ _ _ => Iff.rfl⟩
  | edge r =>
    refine ⟨_,product a propositions,localInfo r,?_⟩
    intro z f x y e
    have h := congrArg Prod.fst e
    have u := congrArg Prod.snd e
    simp only [localInfo] at h u
    simp only [occurs,h,u]
  | neg _ ih =>
    obtain ⟨_,b,s,k⟩ := ih a
    exact ⟨_,b,s,fun z f x y e => not_congr (k z f x y e)⟩
  | both _ _ ih jh =>
    obtain ⟨_,b,s,k⟩ := ih a
    obtain ⟨_,c,t,l⟩ := jh a
    exact ⟨_,product b c,fun x => (s x,t x),fun z f x y e =>
      and_congr (k z f x y (congrArg Prod.fst e)) (l z f x y (congrArg Prod.snd e))⟩
  | choose _ ih =>
    obtain ⟨_,b,s,k⟩ := ih (product a booleans)
    exact ⟨_,powerset b,possible s,fun z f x y e =>
      ⟨project k z f x y e,project k z f y x e.symm⟩⟩

theorem finiteList {qs : List (Tree Bool → Prop)} (p : ∀ q ∈ qs, Query q) :
    ∃ β : Type, Small β ∧ ∃ s : Term → β, ∀ f x y, s x = s y →
      ∀ q ∈ qs, q (mark (.app f x) 0) ↔ q (mark (.app f y) 0) := by
  induction qs with
  | nil => exact ⟨Bool,booleans,fun _ => false,by simp⟩
  | cons q qs ih =>
    obtain ⟨_,b,s,k⟩ := summary (p q List.mem_cons_self) booleans
    obtain ⟨_,c,t,l⟩ := ih (fun r h => p r (List.mem_cons_of_mem _ h))
    refine ⟨_,product b c,fun x => (s (mark x 0),t x),?_⟩
    intro f x y e r h
    rcases List.mem_cons.mp h with rfl | h
    · simpa [mark] using k false (mark f 0) (mark x 0) (mark y 0) (congrArg Prod.fst e)
    · exact l f x y (congrArg Prod.snd e) r h

/-- Allow an arbitrary decision on the entire left operand as well as
the joint answers. No finite number of possible right summaries suffices. -/
theorem miss (pos : 2 ≤ n) {β : Type} (b : Small β) (s : Term → β)
    (keep : ∀ f x y, s x = s y → (alarm f x ↔ alarm f y))
    (ok : Sound n alarm later) :
    ∃ t, Scoped 0 t ∧ ¬ Typable n t ∧ ¬ Detect n alarm later t := by
  let l := fun j f => ∃ x, s x = j ∧ alarm f x
  let r := fun j x => s x = j
  have eq : alarm = Pairs l r := by
    funext f x
    exact propext ⟨fun a => ⟨_,⟨x,rfl,a⟩,rfl⟩,by
      rintro ⟨j,⟨y,u,v⟩,w⟩
      exact (keep f y x (u.trans (Eq.symm w))).mp v⟩
  rw [eq] at ok ⊢
  obtain ⟨xs,all⟩ := b
  apply Classical.byContradiction
  intro no
  have full (i : Fin (xs.length+1)) : Detect n (Pairs l r) later ((line n i).run i.succ) := by
    apply Classical.byContradiction
    intro bad
    exact no ⟨_,Column.Rows.closed _ _,fun t => (off pos i i.succ).mp t rfl,bad⟩
  exact Nat.not_succ_le_self _ (lower pos ok xs all full)

theorem monadic (pos : 2 ≤ n) {qs : List (Tree Bool → Prop)} (p : ∀ q ∈ qs, Query q)
    (uses : ∀ f x y, (∀ q ∈ qs, q (mark (.app f x) 0) ↔ q (mark (.app f y) 0)) →
      (alarm f x ↔ alarm f y)) (ok : Sound n alarm later) :
    ∃ t, Scoped 0 t ∧ ¬ Typable n t ∧ ¬ Detect n alarm later t := by
  obtain ⟨_,b,s,k⟩ := finiteList p
  exact miss pos b s (fun f x y e => uses f x y (k f x y e)) ok

end FrontierResearch.Blot
