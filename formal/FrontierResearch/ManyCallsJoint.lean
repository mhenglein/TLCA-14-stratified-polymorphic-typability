import FrontierResearch.DifferenceCycle
import FrontierResearch.WordRead
import FrontierResearch.RedirectCall

namespace FrontierResearch.ManyCalls
open Term Ty Word Difference Switch Hide

/-- One receiver must accept all entries at one domain in one context.
Only an intermediate condition, not the final test. -/
def Joint (n : Nat) (h : Term) (g : Graph) (v : Nat × Nat → Term) :=
  ∃ Γ a b, Clean (.scope 0) Γ ∧ Deriv n Γ h (.arr a b) ∧
    ∀ e ∈ g, Deriv n Γ (v e) a

def probe (m k : Nat) := Term.lam (give m (.var 0) (fun _ => first k))
def entry (m : Nat) (e : Nat × Nat) := table m [e]

theorem atEdge (p : Fits m g) (h : e ∈ g) : Fits m [e] := by
  intro v hv
  cases List.mem_singleton.mp hv
  exact p _ h

theorem quiet (p : Fits m g) (l : n ≤ k+1) (ok : Joint n (probe m k) g (entry m)) :
    Difference.Quiet g := by
  obtain ⟨Γ,a,b,c,f,z⟩ := ok
  obtain ⟨_,h⟩ := normalize f c
  obtain ⟨_,v⟩ := Relay.bodyAt h
  have clean := pruneClean (n := n) c
  obtain ⟨x,_,vs,head,row,s⟩ := Difference.extract v
  refine Balanced.quiet ⟨heights vs,?_⟩
  rintro ⟨i,j⟩ he
  obtain ⟨hi,hj⟩ := p _ he
  cases row with
  | done => exact (Nat.not_lt_zero i hi).elim
  | take o t =>
    obtain ⟨_,op⟩ := Redirect.lookupArrow head rfl
    obtain ⟨_,dv⟩ := normalize (z _ he) c
    obtain ⟨_,w⟩ := Tail.openAll op clean dv
    have ctx := List.forall_mem_cons.mpr ⟨(h.forget.closed clean).1,clean⟩
    have q := simultaneous (u := fun _ => first k) (.take o t) clean w
      (fun i h => by obtain ⟨_,a,b⟩ := s i h; exact ⟨_,a,_,ctx,b⟩)
    exact q i j hi hj ⟨_,_,l,.nil⟩ ⟨_,_,l,.nil⟩
      ⟨_,_,.nil,.body (site List.mem_cons_self)⟩

theorem types (pos : 1 ≤ n) (p : Fits m g) (good : k+2 ≤ n ∨ Balanced g) :
    ∃ a b, Closed a ∧ Deriv n [] (probe m k) (.arr a b) ∧
      Deriv n [] (table m []) a ∧ ∀ e ∈ g, Deriv n [] (entry m e) a := by
  obtain ⟨a,u,z⟩ := assign k n g good
  have c i := (u i).closed (by simp [Clean])
  have ca := closedArrow (r := m) (fun i _ => c i)
    (show Closed (.arr bottom bottom) from ⟨Nat.zero_lt_one,Nat.zero_lt_one⟩)
  refine ⟨_,_,ca,.lam ca (supply (.var rfl) (fun i _ => weakenClosed (u i))),?_,?_⟩
  · exact tableAt pos (by intro _ h; cases h) c (by simp)
  · intro e h
    apply tableAt pos (atEdge p h) c
    intro b hb; cases List.mem_singleton.mp hb; exact z e h

theorem jointIff (pos : 1 ≤ n) (p : Fits m g) :
    Joint n (probe m k) g (entry m) ↔ k+2 ≤ n ∨ Difference.Quiet g := by
  constructor
  · intro ok
    by_cases hi : k+2 ≤ n
    · exact .inl hi
    exact .inr (quiet p (by omega) ok)
  · intro ok
    obtain ⟨_,_,_,z,_,s⟩ := types pos p (ok.imp_right Quiet.balanced)
    exact ⟨[],_,_,by simp [Clean],z,s⟩

end FrontierResearch.ManyCalls
