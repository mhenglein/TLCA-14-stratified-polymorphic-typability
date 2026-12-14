import FrontierResearch.InheritInput

namespace FrontierResearch.Inherit
open Ty Term Uniform Redirect Third Relay Hide Switch

/-- An input taken under its own binders and one taken elsewhere
can use a common assumption at a new self-application. -/
theorem pass (sc : SelfCall 0 m) (s : Site 0 t u) (z : Site 0 w v)
    (pos : 1 ≤ n) (ok : Joint n (.lam m) (.lam t) (.lam w)) : Joint n dup u v := by
  obtain ⟨Γ,a,_,c,f,x,y⟩ := ok
  obtain ⟨_,p⟩ := normalize f c
  obtain ⟨_,q⟩ := normalize x c
  obtain ⟨_,r⟩ := normalize y c
  obtain ⟨_,b⟩ := bodyAt p
  have cg := pruneClean (n := n) c
  have link := DomainChain.link sc b.forget rfl
  have move := Descent.change sc b rfl
  obtain ⟨le,k,d⟩ := offer s q cg link move pos
  obtain ⟨_,j,e⟩ := offer z r cg link move pos
  have g : TrimEnv n (pruneEnv n Γ) := by
    intro a ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    exact pruned _
  obtain ⟨r,body⟩ := self sc b (List.forall_mem_cons.mpr ⟨q.trim g,g⟩) rfl le
  have h : Deriv n [] dup (.arr (prune n some a).face.face r) :=
    .lam (faceOk (faceOk (q.forget.closed cg))) body
  exact ⟨_,_,_,leavesClean (max k j),weakenClosed h,
    d.free (leavesClean _) pos (by simp [leavesEnv]; omega),
    e.free (leavesClean _) pos (by simp [leavesEnv]; omega)⟩

theorem start (ok : Typable n (.app h t)) : Joint n h t t := by
  obtain ⟨_,_,c,d⟩ := ok
  obtain ⟨_,_,f,x⟩ := appParts d
  exact ⟨_,_,_,c,f,x,x⟩

theorem joint (sc : SelfCall 0 m) (s : Site 0 t u) (z : Site 0 t v)
    (pos : 1 ≤ n) (ok : Typable n (.app (.lam m) (.lam t))) : Joint n dup u v :=
  pass sc s z pos (start ok)

/-- Untyped consequence anywhere in any finite strong reduct. There
is no restriction on the two paths, even when one includes the other. -/
theorem observe (pos : 2 ≤ n) (r : Steps k t y) (i : Inside (.app (.lam m) (.lam a)) y)
    (sc : SelfCall 0 m) (s : Site 0 a u) (z : Site 0 a v)
    (ok : Typable n t) (d : Nat) : Typable n (test d dup u v) :=
  (joint sc s z (by omega) ((ok.steps r).inside i)).build d pos

theorem inheritOne (pos : 1 ≤ n) (sc : SelfCall 0 m) (s : Site 0 t u)
    (ok : Typable n (.app (.lam m) (.lam t))) : Typable n (.app dup u) := by
  obtain ⟨_,_,_,c,f,d,_⟩ := joint sc s s pos ok
  exact ⟨_,_,c,.app f d⟩

end FrontierResearch.Inherit
