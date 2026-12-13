import FrontierResearch.ContactSend

namespace FrontierResearch.Contact
open Ty Fixed Msg Reply

theorem visibleToken (h : Strong n v s) (a : Active s x) (e : v x = .atom i) :
    post x (token i) ∈ s := by
  obtain ⟨u,m⟩ := a
  have t := h _ m
  cases u <;> simp only [Good,Holds,read,e] at t
  · exact (Nat.lt_irrefl 1 (heavy t.2.2)).elim
  · cases t; exact m
  · contradiction

theorem visibleStar (h : Strong n v s) (a : Active s x) (e : v x = anyReply) :
    post x star ∈ s := by
  obtain ⟨u,m⟩ := a
  have t := h _ m
  cases u <;> simp only [Good,Holds,read,e] at t
  · exact (Nat.lt_irrefl 1 (heavy t.2.2)).elim
  · contradiction
  · exact m

theorem visibleCall (h : Strong n v s) (a : Active s x) (e : 1 < mass (v x)) :
    ∃ js b c, post x (call js b c) ∈ s := by
  obtain ⟨u,m⟩ := a
  have t := h _ m
  cases u <;> simp only [Good,Holds,read] at t
  · exact ⟨_,_,_,m⟩
  all_goals rw [t] at e; exact (Nat.lt_irrefl 1 e).elim

theorem copyCall (p : Proper n v) (h : Strong n v s) (a : Active s x ∨ Active s y)
    (e : (v x).sub (table srcs (v ∘ r)) = v y)
    (size : Size n ks) (sep : apart ks srcs) (fx : Away ks (v x)) (fy : Away ks (v y))
    (fr : ∀ i ∈ srcs, Away ks (v (r i))) (z : view ks (v x) = .arr A B) :
    Win n v none (replay srcs x r y) s ks := by
  let σ := table srcs (v ∘ r)
  have pr : Proper n σ := tableProper (fun i _ => p (r i))
  have fixKey : ∀ k ∈ ks, σ k = .atom k := fun k m => if_neg (sep k m)
  have d : view ks (v y) = .arr (A.sub σ) (B.sub σ) := by
    rw [← e,viewSub _ pr fixKey (sameLeading _ (Nat.ne_of_gt (heavy z)) _),z,sub]
  have vis : ∃ js a b, post x (call js a b) ∈ s ∨ post y (call js a b) ∈ s := by
    rcases a with l | r
    · obtain ⟨_,_,_,m⟩ := visibleCall h l (heavy z)
      exact ⟨_,_,_,.inl m⟩
    · obtain ⟨_,_,_,m⟩ := visibleCall h r (heavy d)
      exact ⟨_,_,_,.inr m⟩
  let w := more v A B (A.sub σ) (B.sub σ) atom
  have cx := cleanView p z
  have cy := cleanView p d
  have tx : view ks (w (up x)) = .arr (w 0) (w 1) := by simp only [w,atUp]; exact z
  have ty : view ks (w (up y)) = .arr (w 2) (w 3) := by simp only [w,atUp]; exact d
  refine ⟨_,_,.calls vis sep,w,moreUp,extend p cx.1 cx.2 cy.1 cy.2 (properAtom _),?_,?_⟩
  · simp only [copying,strongCons,strongAppend,strongTwin,strongGuard,strongMove]
    refine ⟨⟨size,by simp only [w,atUp]; exact fx,tx⟩,
      ⟨size,by simp only [w,atUp]; exact fy,ty⟩,⟨?_,?_⟩,?_⟩
    · have eq : w ∘ up ∘ r = v ∘ r := by funext i; simp only [Function.comp_apply,w,atUp]
      rw [eq]; rfl
    · intro k m u g
      obtain ⟨i,q,rfl⟩ := List.mem_map.mp g
      simp only [w,Function.comp_apply,atUp,fr i q k m]; exact Nat.le_refl 0
    · rw [moreUp]; exact h
  · have lt := costCopy (r := up ∘ r) (ls := srcs) tx ty srcs
    simp only [copying,costCons,costAppend,costGuard,costMove,fee,w,atUp,moreUp] at lt ⊢
    omega

theorem copy (p : Proper n v) (h : Strong n v s) (a : Active s x ∨ Active s y)
    (e : (v x).sub (table srcs (v ∘ r)) = v y) :
    New n (Win n v none (replay srcs x r y) s) := by
  apply fresh n srcs (v x :: v y :: srcs.map (v ∘ r))
  intro ks sz _ sep f
  have fx := f (v x) (by simp)
  have fy := f (v y) (by simp)
  have fr : ∀ i ∈ srcs, Away ks (v (r i)) :=
    fun i m => f _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem m)))
  have lt : cost v s < cost v (replay srcs x r y :: s) := by
    rw [costCons,fee]; have := positive (v x); split <;> omega
  have q := (readView sz.1 (p x).2 (p x).1 fx (sz.enough (p x).2)).symm
  cases z : view ks (v x) with
  | ref =>
    have cl := viewClosed ks (p x).1
    rw [z] at cl
    exact (Nat.not_lt_zero _ cl).elim
  | all =>
    have l := viewFlatEnd (sz.enough (p x).2)
    rw [z,leading] at l; contradiction
  | arr => exact copyCall p h a e sz sep fx fy fr z
  | atom i =>
    rw [z,packToken] at q
    by_cases t : i ∈ ks
    · rw [if_pos t] at q
      rw [q] at e
      have b : v y = anyReply := e.symm
      have vis := a.imp (fun l => visibleStar h l q) (fun r => visibleStar h r b)
      exact ⟨_,_,.stars vis,v,rfl,p,strongCons.mpr ⟨q,strongCons.mpr ⟨b,h⟩⟩,
        by simpa [costCons,fee] using lt⟩
    rw [if_neg t] at q
    rw [q,sub,table] at e
    by_cases m : i ∈ srcs
    · rw [if_pos m,Function.comp_apply] at e
      refine ⟨_,_,.intercept m,v,rfl,p,strongCons.mpr ⟨q,strongCons.mpr ⟨?_,h⟩⟩,?_⟩
      · simp only [Good,Holds,tableNil,subId,e]
      · have ne : srcs ≠ [] := by rintro rfl; contradiction
        simp only [costCons,fee,if_neg ne,↓reduceIte,e]
        have := positive (v x)
        omega
    rw [if_neg m] at e
    have vis := a.imp (fun l => visibleToken h l q) (fun r => visibleToken h r e.symm)
    exact ⟨_,_,.echo vis m,v,rfl,p,strongCons.mpr ⟨q,strongCons.mpr ⟨e.symm,h⟩⟩,
      by simpa [costCons,fee] using lt⟩

end FrontierResearch.Contact
