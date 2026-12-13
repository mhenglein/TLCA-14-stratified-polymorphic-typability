import FrontierResearch.ContactLift

namespace FrontierResearch.Contact
open Ty Fixed Msg Reply

theorem zipKeys {xs ys : List Nat} (nd : xs.Nodup) (len : xs.length = ys.length) :
    xs.map (wire xs ys) = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons i xs ih =>
    cases ys with
    | nil => simp at len
    | cons j ys =>
      obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
      have e := ih (ys := ys) d (by simpa using len)
      let g := wire (i :: xs) (j :: ys)
      have eq : xs.map g = xs.map (wire xs ys) := by
        apply List.map_congr_left
        intro k m
        unfold g; rw [wire,if_neg (by rintro rfl; exact ne m)]
      change (i :: xs).map g = _
      rw [List.map_cons,eq,e]; simp [g,wire]

theorem expose (e : view xs A = .arr a b) (fr : Away xs A) (f : Nat → Nat)
    (names : xs.map f = ks) :
    (.arr a b : Ty).sub (table xs (atom ∘ f)) = view ks A := by
  rw [← e,align _ _ fr,names]

theorem atUp : more v a b c d σ (up x) = v x := congrFun moreUp x
theorem atCell : more v a b c d σ (cell x) = σ x := congrFun moreCell x

theorem moreAfter : more v a b c d σ ∘ cell ∘ f = σ ∘ f := by
  funext i; exact atCell

theorem cleanView (p : Proper n v) (e : view xs (v x) = .arr a b) :
    Closed (.arr a b) ∧ Trim n (.arr a b) := by
  rw [← e]; exact ⟨viewClosed _ (p x).1,viewTrim _ (p x).2⟩

theorem properAtom (n : Nat) : Proper n atom := fun _ => ⟨True.intro,True.intro⟩

theorem meet (p : Proper n v) (h : Strong n v s)
    (i : Size n srcs) (fi : Away srcs (v x)) (ei : view srcs (v x) = .arr (v a) (v b))
    (j : Size n js) (fj : Away js (v x)) (ej : view js (v x) = .arr (v c) (v d)) :
    Size n ks → apart srcs ks → apart js ks → (∀ x, Away ks (v x)) →
    Win n v (some (call srcs a b)) (post x (call js c d)) s ks := by
  intro size pi pj fr
  let f := wire srcs ks
  have ef := zipKeys i.1 (i.2.trans size.2.symm)
  let g := wire js ks
  have eg := zipKeys j.1 (j.2.trans size.2.symm)
  have l := expose ei fi f ef
  have r := expose ej fj g eg
  let A := (v a).sub (table srcs (atom ∘ f))
  let B := (v b).sub (table srcs (atom ∘ f))
  have z : view ks (v x) = .arr A B := l.symm
  have cp := cleanView p z
  let w := more v A B A B atom
  refine ⟨_,_,.meet i.1 j.1 ef eg pi pj,w,moreUp,
    extend p cp.1 cp.2 cp.1 cp.2 (properAtom _),?_,?_⟩
  · simp only [meeting,strongAppend,strongTwin,strongCarriers,strongGuard,strongMove,w,
      atUp,moreUp,atCell,moreAfter]
    refine ⟨⟨⟨⟨l.trans z,r.trans z⟩,fun _ _ => trivial⟩,?_⟩,h⟩
    intro k m y q
    simp only [List.mem_cons,List.not_mem_nil,or_false] at q
    rcases q with rfl | rfl | rfl | rfl <;> rw [atUp] <;>
      exact Nat.le_of_eq (fr _ _ m)
  · simp only [meeting,costAppend,costCarriers,costGuard,costMove,w,moreUp,costCons,fee]
    have l1 := @costTwin w srcs (cell ∘ wire srcs ks) (up a) (up b) 0 1
    have l2 := @costTwin w js (cell ∘ wire js ks) (up c) (up d) 0 1
    simp only [w,atUp,show w 0 = A from rfl,show w 1 = B from rfl] at l1 l2
    have := pairMass ei
    have := pairMass ej
    have := pairMass z
    have := positive (v x)
    omega

theorem heavy (e : view ks a = .arr b c) : 1 < mass a := by
  have := pairMass e
  have := positive b
  omega

theorem clash (p : Proper n v) (h : Strong n v s) (l : Good n v (post x u))
    (r : Good n v (post x w)) (ne : u ≠ w)
    (sz : Size n ks) (pi : apart (labels (post x u)) ks)
    (pj : apart (labels (post x w)) ks) (f : ∀ x, Away ks (v x)) :
    Win n v (some u) (post x w) s ks := by
  cases u <;> cases w <;> simp only [Good,Holds,read] at l r
  · exact meet p h l.1 l.2.1 l.2.2 r.1 r.2.1 r.2.2 sz pi pj f
  all_goals first
    | exact (ne rfl).elim
    | exact (ne (congrArg token (Ty.atom.inj (l.symm.trans r)))).elim
    | cases l.symm.trans r
    | (have z := heavy l.2.2; rw [r] at z; exact (Nat.lt_irrefl 1 z).elim)
    | (have z := heavy r.2.2; rw [l] at z; exact (Nat.lt_irrefl 1 z).elim)

end FrontierResearch.Contact
