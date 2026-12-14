import FrontierResearch.OverlapDomain

namespace FrontierResearch.Overlap
open Term Ty Shell Redirect

theorem undo (g : Closes n Γ a b j) (c : Clean (.scope 0) Γ)
    (ca : Closed a) (ha : Trim n a) (d : Reduced n Γ t b q) :
    ∃ r, Reduced n Γ t a r := by
  induction g generalizing q with
  | nil => exact ⟨_,d⟩
  | step _ m p ih =>
    obtain ⟨_,w⟩ := Uniform.reopen d c (p.keep ca ha).1 (of_decide_eq_true m).2
    exact ih w

theorem zero (z : a.leading = 0) : strip a = a := by
  cases a <;> first | rfl | cases z

/-- A delayed term sharing any type with an occurrence of a
long variable can take the original assumption of that variable.
There is no condition on the free variables of the delayed term. -/
theorem recover (le : n ≤ d+1) (l : d+1 ≤ a.rightLen) (c : Clean (.scope 0) Γ)
    (e : Γ[i]? = some a) (h : Trim n a)
    (v : Reduced n Γ (.var i) b p) (w : Reduced n Γ (hold d t) b q) :
    Deriv n Γ (hold d t) a := by
  obtain ⟨_,_,_,_,f,o,g,_⟩ := v.decompose
  cases f with
  | var r =>
    rw [e] at r
    cases r
    have ca := c _ (List.mem_of_getElem? e)
    obtain ⟨u,z,s,y⟩ := Fixed.through o g ca h
    obtain ⟨cu,hu⟩ := s.keep ca h
    obtain ⟨_,wu⟩ := undo y c cu hu w
    obtain ⟨u',z',s',y'⟩ := Fixed.restore Γ h ca
    obtain ⟨cu',hu'⟩ := s'.keep ca h
    have gap := (LastSlot.toArrowMore s le l).symm.trans (LastSlot.toArrowMore s' le l)
    rw [zero z,zero z'] at gap
    exact Redirect.finish y' (domains wu c hu gap cu' hu')

theorem pruned (le : n ≤ d+1) (l : d+1 ≤ a.rightLen) (c : Clean (.scope 0) Γ)
    (e : Γ[i]? = some a) (v : Deriv n Γ (.var i) b) (w : Deriv n Γ (hold d t) b) :
    Deriv n (pruneEnv n Γ) (hold d t) (prune n some a) := by
  obtain ⟨_,v'⟩ := normalize v c
  obtain ⟨_,w'⟩ := normalize w c
  exact recover le (by rwa [Grow.pruneLength]) (pruneClean c)
    (by simp [pruneEnv,e]) (Ty.pruned _) v' w'

end FrontierResearch.Overlap
