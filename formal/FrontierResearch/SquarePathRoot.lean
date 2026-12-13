import FrontierResearch.SelfPathExact

namespace FrontierResearch.SquarePath
open Term Blot Width Distribute

/-- Inspect an immediate child, contract at the root or distribute
at the root. The path leading to this exit may act at any depth. -/
inductive Top : Term → Term → Prop where
  | left : Top (.app t x) t
  | right : Top (.app f t) t
  | body : Top (.lam t) t
  | beta : Top (.app (.lam t) s) (t.subst (single s))
  | spread : Spread t u → Top (.app (.lam t) s.discard) (.app (.lam u) s)

theorem Top.keep (e : Top t u) (pos : 2 ≤ n) (a : Typable n t) : Typable n u := by
  apply Exit.keep _ pos a
  cases e with
  | left => exact .left
  | right => exact .right
  | body => exact .body
  | beta => exact .step .root
  | spread q => exact .spread (.root q)

def Safe (n : Nat) (s : Term) := Typable n s ∨
  ∃ f x, s = .app f x ∧ Thin 0 dup f ∧ Typable n (.app x x)

theorem Safe.top (h : Safe n s) (pos : 2 ≤ n) (e : Top s u) : Typable n u := by
  rcases h with d | ⟨f,x,rfl,l,a⟩
  · exact e.keep pos d
  cases e with
  | left => exact thin (by omega) (monotone (by omega) strictOne.1) l
  | right => exact a.argument
  | beta =>
    cases l with
    | lam q => exact thin (by omega) a (q.plug (.refl _))
  | spread p =>
    have d := (dupDiscard n _).mpr ⟨pos,discardBody (by omega) a.argument⟩
    exact (distribute pos p _ .hole).mp (thin (by omega) d (.app l (.refl _)))

theorem Safe.erase (h : Safe n s) (pos : 2 ≤ n) (e : Thin 0 s u) : Safe n u := by
  rcases h with d | ⟨f,x,rfl,l,a⟩
  · exact .inl (thin (by omega) d e)
  cases e with
  | @hole _ i _ =>
    have c : Scoped (i+1) (.var i) := Nat.lt_succ_self _
    exact .inl (monotone (by omega) (normalOne (Hide.normalAt .var c)))
  | app p q => exact .inr ⟨_,_,rfl,l.trans p,thin (by omega) a (.app q q)⟩

theorem Safe.swap (h : Safe n s) (e : SwapStep n s u) : Safe n u := by
  rcases h with d | ⟨f,x,rfl,l,a⟩
  · exact .inl (d.swap e)
  cases e with
  | root _ p => exact (SelfPath.noSwap (SelfPath.short l) p).elim
  | fn p => obtain ⟨_,_,q⟩ := swapSite p; exact (normal .dup l q).elim
  | arg p => exact .inr ⟨_,_,rfl,l,(a.swap (.fn p)).swap (.arg p)⟩

theorem Safe.exit (h : Safe n s) (pos : 2 ≤ n) (e : Exit s u) : Safe n u := by
  rcases h with d | ⟨f,x,rfl,l,a⟩
  · exact .inl (e.keep pos d)
  have hh : Safe n (.app f x) := .inr ⟨_,_,rfl,l,a⟩
  cases e with
  | left => exact .inl (hh.top pos .left)
  | right => exact .inl a.argument
  | step p =>
    cases p with
    | root => exact .inl (hh.top pos .beta)
    | fn q => exact (normal .dup l q).elim
    | arg q => exact .inr ⟨_,_,rfl,l,(a.step (.fn q)).step (.arg q)⟩
  | spread p =>
    cases p with
    | root q => exact .inl (hh.top pos (.spread q))
    | fn q => obtain ⟨_,_,z⟩ := q.site; exact (normal .dup l z).elim
    | arg q =>
      have b := q.keep pos
      exact .inr ⟨_,_,rfl,l,(b.app b .hole).mp a⟩

end FrontierResearch.SquarePath
