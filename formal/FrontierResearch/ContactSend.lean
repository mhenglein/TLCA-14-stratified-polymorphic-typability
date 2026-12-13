import FrontierResearch.ContactMeet

namespace FrontierResearch.Contact
open Ty Fixed Msg Reply

theorem packToken (ks : List Nat) (i : Nat) :
    pack ks (.atom i) = if i ∈ ks then anyReply else .atom i := by
  induction ks with
  | nil => simp [pack]
  | cons k ks ih =>
    by_cases m : i ∈ ks
    · simp [pack,ih,m,bindKey,anyReply,depth]
    by_cases e : i = k
    · subst k; simp [pack,ih,m,bindKey,anyReply,depth,close]
    · simp [pack,ih,m,e,Ne.symm e,bindKey,depth]

theorem openToken (o : Opens n (.atom i) b k) : b = .atom i := by cases o; rfl

theorem sendCall (pos : 1 ≤ n) (p : Proper n v) (h : Strong n v s)
    (i : Size n srcs) (fi : Away srcs (v x)) (ei : view srcs (v x) = .arr (v a) (v b))
    (j : Size n js) (fj : Away js (v y))
    (o : Opens n (v x) (view js (v y)) (v x).leading) :
    Size n ks → apart js ks → (∀ x, Away ks (v x)) →
    Win n v (some (call srcs a b)) (transmit js x y) s ks := by
  intro size sep fr
  have f1 := fr x
  have f2 : Away ks (view js (v y)) :=
    fun i m => (depthView _ (sep.rev _ m)).trans (fr y i m)
  let f := wire srcs ks
  have ef := zipKeys i.1 (i.2.trans size.2.symm)
  let A := (v a).sub (table srcs (atom ∘ f))
  let B := (v b).sub (table srcs (atom ∘ f))
  have z : view ks (v x) = .arr A B := (expose ei fi f ef).symm
  obtain ⟨σ,pr,prot,d⟩ := shared o pos (p x).1 (p x).2
    (viewFlatEnd (j.enough (p y).2)) size.1 size.2 f1 f2 z
  let w := more v A B (A.sub (table ks σ)) (B.sub (table ks σ)) σ
  have cx := cleanView p z
  have cy := cleanView p d
  have tx : view ks (w (up x)) = .arr (w 0) (w 1) := by simp only [w,atUp]; exact z
  have ty : view js (w (up y)) = .arr (w 2) (w 3) := by simp only [w,atUp]; exact d
  refine ⟨_,_,.serve,w,moreUp,extend p cx.1 cx.2 cy.1 cy.2 pr,?_,?_⟩
  · simp only [sending,strongCons,strongAppend,strongTwin,strongGuard,strongMove]
    refine ⟨⟨size,by simp only [w,atUp]; exact f1,tx⟩,⟨j,by simp only [w,atUp]; exact fj,ty⟩,⟨⟨?_,?_⟩,?_⟩,?_⟩
    · rw [moreCell]; rfl
    · intro k m
      have bnd := viewCost size.1 (p x).2 (p x).1 f1 k m
      rw [z,depth,Batch.costLe] at bnd
      intro t q
      rcases (by simpa using q : t = 0 ∨ t = 1) with rfl | rfl
      · exact bnd.1
      · exact bnd.2
    · intro k m y e
      obtain ⟨i,q,rfl⟩ := List.mem_map.mp e
      simp only [w,atCell,prot i q k m]; exact Nat.le_refl 0
    · rw [moreUp]; exact h
  · have lt := costCopy (r := cell) (ls := ks) tx ty [0]
    simp only [sending,costCons,costAppend,costGuard,costMove,fee,w,atUp,moreUp] at *
    simp only [List.cons_ne_nil,↓reduceIte] at lt
    omega

theorem send (pos : 1 ≤ n) (p : Proper n v) (h : Strong n v s)
    (a : Good n v (post x u)) (e : Good n v (transmit js x y)) :
    Size n ks → apart js ks → (∀ x, Away ks (v x)) →
    Win n v (some u) (transmit js x y) s ks := by
  intro sz sep fr
  simp only [Good] at e
  obtain ⟨j,fj,o⟩ := e
  have lt : cost v s < cost v (transmit js x y :: s) := by
    rw [costCons,fee]; have := positive (v y); omega
  cases u with
  | call =>
    rw [Good] at a
    exact sendCall pos p h a.1 a.2.1 a.2.2 j fj o sz sep fr
  | star => exact ⟨_,_,.absorb,v,rfl,p,h,lt⟩
  | token i =>
    simp only [Good,Holds,read] at a
    rw [a] at o
    have q := (readView j.1 (p y).2 (p y).1 fj (j.enough (p y).2)).symm
    rw [openToken o,packToken] at q
    by_cases m : i ∈ js
    · rw [if_pos m] at q
      exact ⟨_,_,.release m,v,rfl,p,strongCons.mpr ⟨q,h⟩,by simpa [costCons,fee] using lt⟩
    · rw [if_neg m] at q
      exact ⟨_,_,.pass m,v,rfl,p,strongCons.mpr ⟨q,h⟩,by simpa [costCons,fee] using lt⟩

end FrontierResearch.Contact
