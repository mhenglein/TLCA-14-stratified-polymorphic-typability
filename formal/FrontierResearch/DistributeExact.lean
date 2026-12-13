import FrontierResearch.DistributeCall

namespace FrontierResearch.Distribute
open Term Ty Only

/-- First parameter unused. Each occurrence of p must be the operator
of an application. The relation keeps every supplied argument in place. -/
abbrev Spread := ReplaceCalls Term.var delayed 0

theorem forward (p : Spread t u) :
    Converts n (.app (.lam t) s.discard) (.app (.lam u) s) := by
  intro Γ a q d c
  obtain ⟨_,_,_,_,k,o,g,_⟩ := d.decompose
  cases k with
  | app f v =>
    obtain ⟨_,_,_,_,k',o',g',_⟩ := f.decompose
    cases k' with
    | lam _ _ body =>
      cases o'
      cases g'
      obtain ⟨b,e,w⟩ := strip v
      have z := w.closed c
      have l := replace (delayHead e) body p (.here (fun _ h => e.guard h))
        (by simp [Clean,z]; exact c)
      exact ⟨_,Redirect.finish g (Redirect.replay o (.app (.lam z l) w)),.refl _⟩

theorem backward (pos : 2 ≤ n) (p : Spread t u) :
    Converts n (.app (.lam u) s) (.app (.lam t) s.discard) := by
  intro Γ a q d c
  obtain ⟨_,_,_,_,k,o,g,_⟩ := d.decompose
  cases k with
  | app f v =>
    obtain ⟨_,_,_,_,k',o',g',_⟩ := f.decompose
    cases k' with
    | lam ca _ body =>
      cases o'
      cases g'
      have z := waitClosed 1 ca
      have l := replace (resumeHead pos ca) body p.flip (.here (fun _ h => waitFresh 1 h))
        (by simp [Clean,z]; exact c)
      have w := v.forget.discard c
      exact ⟨_,Redirect.finish g (Redirect.replay o (.app (.lam z l) w)),.refl _⟩

/-- Move the unused binder from the argument to all calls, keeping
the remaining term shared. True in arbitrary surrounding contexts. -/
theorem distribute (pos : 2 ≤ n) (p : Spread t u) (s : Term) :
    SameAt n (.app (.lam t) s.discard) (.app (.lam u) s) :=
  fun c => ⟨(forward p).use c,(backward pos p).use c⟩

end FrontierResearch.Distribute
