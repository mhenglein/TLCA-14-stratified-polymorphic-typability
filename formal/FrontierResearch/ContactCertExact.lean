import FrontierResearch.ContactCertTrace
import FrontierResearch.ContactInspect
import FrontierResearch.ContactCutExact

namespace FrontierResearch.Contact.Trial
open Walk

theorem fromRun (a : Walk.run n k q s = true) : Hit (expand n) k (q,s) :=
  fromRunWith (fun b => (inspectExact b).mpr) a

theorem rejectsNever (a : rejects n d t = true) (ok : detect n k t = true) : False :=
  (checked a).excludes (fromRun ok)

theorem rejectSound (pos : 1 ≤ n) (a : rejects n d t = true) : ¬Typable n t := by
  intro h
  obtain ⟨_,r⟩ := (detectExact pos _).mpr h
  exact rejectsNever a r

theorem hitExact (pos : 1 ≤ n) (le : tightCutoff n t ≤ k) :
    Hit (expand n) k (start t) ↔ Typable n t :=
  ⟨hitSound pos,fun h => fromRun ((tightExact pos le).mpr h)⟩

end FrontierResearch.Contact.Trial
