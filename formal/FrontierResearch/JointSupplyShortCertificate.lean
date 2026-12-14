import FrontierResearch.JointSupplyShortBoundary
import FrontierResearch.JointSupplyDerive

namespace FrontierResearch.JointSupply.Short
open Term Shell Relay MixedClose

theorem Steps.trans (h : Steps n t u) (k : Steps n u v) : Steps n t v := by
  induction h with
  | nil => exact k
  | cons s _ ih => exact .cons s (ih k)

theorem Steps.inside (s : Steps n t u) (c : Context) : Steps n (c.fill t) (c.fill u) := by
  induction s with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.inside c) ih

theorem Steps.lam (s : Steps n t u) : Steps n (.lam t) (.lam u) :=
  s.inside (.lam .hole)

theorem Steps.app (s : Steps n t u) (r : Steps n v w) : Steps n (.app t v) (.app u w) :=
  (s.inside (.fn .hole v)).trans (r.inside (.arg u .hole))

theorem Steps.delay (s : Steps n t u) : Steps n t.discard u.discard :=
  s.shifted.lam

theorem Entries.spine (s : Entries n rs ss) (h : Steps n t u) :
    Steps n (run t (rs.map Term.shift)) (run u (ss.map Term.shift)) := by
  induction s generalizing t u with
  | nil => exact h
  | cons p _ ih => exact ih (h.app p.shifted)

theorem Steps.release {rs ss : List Term} (s : Entries n rs ss) (h : Steps n t v)
    (w : Uses ss.length 0 v u.shift) (l : ss.length+2 ≤ n) :
    Steps n (.app (.lam t) (supply rs)) (retain ss u) :=
  (h.lam.app (s.spine (.nil (t := .var 0))).lam).trans (.cons (.under .hole w l) .nil)

theorem answer {r : Nat → Nat} (s : Entries n ts us)
    (h : Compiled (n-2) m us es) (pos : 2 ≤ n) (l : ∀ i, i < m → n ≤ r i+1) :
    Contact.Local.decideTerm n (original m r ts) = true ↔
      ∃ a, Solution (JointSupply.data n r es) a := by
  rw [listAgreement s h pos l,← JointSupply.agreement h pos l]
  exact Certificate.answer h pos l

end FrontierResearch.JointSupply.Short
