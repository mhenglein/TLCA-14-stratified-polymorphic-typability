import FrontierResearch.ColumnLimit

namespace FrontierResearch.Column
open Term

/-- Sound alarms never reject a positive, including after mixing. -/
theorem rejectSound (pos : 2 ≤ n) {d : Tests k} (ok : d.sound n) (r : Rows n h) (i : Fin h)
    (b : Tests.reject (k := k) d r i) : ¬ Typable n (r.run i) := by
  intro a
  obtain ⟨s,m,y⟩ := b
  have p := (mixSafe pos _ _).mp m i a
  rcases y with ⟨j,l,r⟩ | z | z | ⟨_,_,e,z⟩
  · exact ok.1 _ _ j p l r
  · exact ok.2 _ p.function z
  · exact ok.2 _ p.argument z
  · exact ok.2 _ (p.step e) z

/-- One pair for each eligible position suffices on this family. -/
def checkAt (n h : Nat) : Tests h where
  left i f := ∃ r : Rows n h, r.fn = f ∧ ¬ r.agree i
  right i t := pick n i = t
  later _ := False

theorem safeAt (pos : 2 ≤ n) (h : Nat) : (checkAt n h).sound n := by
  refine ⟨?_,fun _ _ z => z⟩
  rintro _ _ i p ⟨r,rfl,b⟩ e
  rw [← show pick n i = _ from e] at p
  exact b ((r.lookup pos i).mp p)

theorem sharp (pos : 2 ≤ n) (r : Rows n h) (i : Fin h) :
    (checkAt n h).reject r i ↔ ¬ Typable n (r.run i) := by
  refine ⟨rejectSound pos (safeAt pos h) r i,fun bad => ?_⟩
  exact ⟨r,fun _ x => x,.inl ⟨i,⟨r,rfl,fun e => bad ((r.lookup pos i).mpr e)⟩,rfl⟩⟩

/-- If the left side sends one message before learning the selector,
its message must distinguish every h-bit string. No computability or
locality assumption is imposed on the message or its recipient. -/
theorem distinguish (pos : 2 ≤ n) {A : Type} (send : Term → A) (read : A → Term → Prop)
    (works : ∀ b : Fin h → Bool, ∀ i : Fin h,
      read (send (storeBits n b).fn) (pick n i) ↔ Typable n ((storeBits n b).run i))
    {b c : Fin h → Bool} (same : send (storeBits n b).fn = send (storeBits n c).fn) : b = c := by
  funext i
  have g := (works b i).trans (indexed pos b i)
  rw [same] at g
  have z := g.symm.trans ((works c i).trans (indexed pos c i))
  cases e : b i <;> cases f : c i <;> first | rfl | simp [e,f] at z

end FrontierResearch.Column
