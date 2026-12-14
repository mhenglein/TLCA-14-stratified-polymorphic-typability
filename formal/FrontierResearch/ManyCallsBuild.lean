import FrontierResearch.ManyCallsExtract
import FrontierResearch.UsedExact

namespace FrontierResearch.ManyCalls
open Term Ty Word Difference Switch Hide

theorem tableUniform (pos : 1 ≤ n) (p : Fits m g) (ca : ∀ i, Closed (a i))
    (ok : ∀ e ∈ g, Accepts n a e) (e : Nat × Nat) (h : e ∈ g) :
    Deriv n [] (entry m e) (arrow m a answer) := by
  apply tableAt pos (atEdge p h) ca
  intro b hb
  cases List.mem_singleton.mp hb
  exact ok e h

theorem collect (pos : 1 ≤ n) (c : Clean (.scope 0) Γ) (z : Γ[0]? = some bottom)
    (calls : ∀ e ∈ g, ∃ b, Deriv n Γ (.app (.var 1) (entry m e)) b) :
    Deriv n Γ (passives m g) bottom := by
  induction g with
  | nil => exact .var z
  | cons e g ih =>
    have h := ih (fun q h => calls q (List.mem_cons_of_mem _ h))
    obtain ⟨b,v⟩ := calls e List.mem_cons_self
    exact .app (fromLeaf h pos (a := .arr b bottom) ⟨v.closed c,Nat.zero_lt_one⟩) v

theorem upper (pos : 1 ≤ n) (p : Fits m g) (ok : k+2 ≤ n ∨ Balanced g) :
    Typable n (test m k g) := by
  obtain ⟨a,d,e⟩ := assign k n g ok
  have c i := (d i).closed (by simp [Clean])
  have s : Deriv n [] (table m []) (arrow m a answer) :=
    tableAt pos (empty m) c (by simp)
  have ca := s.closed (by simp [Clean])
  let P := Ty.arr (arrow m a answer) (pad k (arrow m a answer))
  let Γ := [bottom,P]
  have b : Closed bottom := Nat.zero_lt_one
  have proj : Deriv n [] (first k) P := padFirst k ca
  have cp := proj.closed (by simp [Clean])
  have cl : Clean (.scope 0) Γ := by simp [Γ,Clean,cp,b]
  have x : Deriv n Γ (.var 1) P := .var rfl
  have ps := collect (m := m) (g := g) pos cl rfl
    (fun i h => ⟨_,.app x (weakenClosed (tableUniform pos p c e i h))⟩)
  have act : Deriv n Γ (active m k (.var 1)) answer :=
    supply (Used.along k (.app x (weakenClosed s))) (fun i _ => weakenClosed (d i))
  exact ⟨[],_,by simp [Clean],.app (.lam cp (.lam b (.app
    (fromLeaf ps pos (a := .arr answer bottom) ⟨act.closed cl,b⟩) act))) proj⟩

theorem exact (pos : 1 ≤ n) (p : Fits m g) :
    Typable n (test m k g) ↔ k+2 ≤ n ∨ Difference.Quiet g := by
  constructor
  · intro d
    by_cases hi : k+2 ≤ n
    · exact .inl hi
    exact (jointIff pos p).mp (requireJoint p (by omega) d)
  · intro h
    exact upper pos p (h.imp_right Difference.Quiet.balanced)

theorem equivalence (pos : 1 ≤ n) (p : Fits m g) :
    Typable n (test m k g) ↔ Typable n (Difference.program m k g) :=
  (exact pos p).trans (Difference.criterion pos p).symm

end FrontierResearch.ManyCalls
