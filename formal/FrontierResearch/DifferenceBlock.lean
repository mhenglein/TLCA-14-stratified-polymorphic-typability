import FrontierResearch.WordBlock
import FrontierResearch.TailGap

namespace FrontierResearch.Difference
open Term Ty Word

/-- Read a curried application from the outside in. Later arguments
are stored earlier in the list, in the order of de Bruijn slots.
A quantifier prefix may be opened after each application. -/
inductive Row (n : Nat) : Nat → Ty → List Ty → Prop where
  | done : Row n 0 t []
  | take : Opens n b c j → Row n m c vs → Row n (m+1) (.arr a b) (vs ++ [a])

theorem Row.length (h : Row n m a vs) : vs.length = m := by
  induction h with
  | done => rfl
  | take _ _ ih => simp [ih]

/-- Generalizing a result at the very end is immaterial. An intermediate
result already at an arrow cannot end with a generalization. -/
theorem Row.discardLast (h : Row n m a vs) (g : Closes n Γ b a k) : Row n m b vs := by
  cases h with
  | done => exact .done
  | take o p => cases g; exact .take o p

theorem extract (d : Reduced n Γ (give m f u) b q) :
    ∃ a p vs, Reduced n Γ f a p ∧ Row n m a vs ∧
      ∀ i, i < m → ∃ c, vs[i]? = some c ∧ Deriv n Γ (u i) c := by
  induction m generalizing f with
  | zero => exact ⟨_,_,[],d,.done,by simp⟩
  | succ m ih =>
    obtain ⟨_,_,vs,z,h,e⟩ := ih d
    obtain ⟨_,_,_,_,w,o,g,_⟩ := z.decompose
    cases w with
    | app l r =>
      refine ⟨_,_,_,l,.take o (h.discardLast g),?_⟩
      intro i hi
      by_cases x : i = m
      · subst i
        exact ⟨_,by simp [h.length],r.forget⟩
      obtain ⟨c,k,v⟩ := e i (by omega)
      exact ⟨c,by rw [List.getElem?_append_left (by rw [h.length]; omega)]; exact k,v⟩

/-- The same row works on *every* abstraction at the head type.
The openings are performed on bodies under the parameter assumptions. -/
theorem Row.under (h : Row n m a vs) (c : Clean (.scope 0) Γ)
    (d : Reduced n Γ (wrap m t) a q) :
    ∃ b r, Reduced n (vs ++ Γ) t b r := by
  induction h generalizing Γ q with
  | done => exact ⟨_,_,d⟩
  | @take b x j m vs a o _ ih =>
    obtain ⟨_,z⟩ := Relay.bodyAt d
    have clean := List.forall_mem_cons.mpr
      (show Closed a ∧ Clean (.scope 0) Γ from ⟨(d.forget.closed c).1,c⟩)
    obtain ⟨_,v⟩ := Tail.openAll o clean z
    rw [List.append_assoc]
    exact ih clean v

end FrontierResearch.Difference
