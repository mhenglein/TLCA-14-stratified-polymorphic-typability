import FrontierResearch.ContactNames

namespace FrontierResearch.Contact
open Ty Fixed Batch

/-- Receiver keys must be fresh for the entire captured context as
well as for the return. The caller is free to allocate its own keys later. -/
theorem reservation (pos : 1 ≤ n) (d : Reduced n Γ t b flag)
    (c : Clean (.scope 0) Γ) (h : TrimEnv n Γ) :
    ∃ bound, ∀ ys : List Nat, ys.Nodup → ys.length = blockLimit n →
    (∀ y ∈ ys, bound ≤ y) →
      (∀ y ∈ ys, Clean (.fresh y) Γ) ∧ Away ys b ∧
      ∃ a, Core n Γ t a ∧ Opens n a (view ys b) a.leading ∧
        (view ys b).leading = 0 ∧ b = pack ys (view ys b) := by
  have finite : ∃ k, ∀ a ∈ b :: Γ, a.bound ≤ k := by
    generalize b :: Γ = g
    induction g with
    | nil => exact ⟨0,by simp⟩
    | cons a xs ih =>
      obtain ⟨k,p⟩ := ih
      refine ⟨max k a.bound,fun w q => ?_⟩
      rcases List.mem_cons.mp q with rfl | q
      · exact Nat.le_max_right _ _
      · exact Nat.le_trans (p w q) (Nat.le_max_left _ _)
  obtain ⟨k,le⟩ := finite
  refine ⟨k,fun ys nd len gt => ?_⟩
  have early : ∀ i ∈ ys, Clean (.fresh i) (b :: Γ) :=
    fun i m a q => freshAbove a (Nat.le_trans (le a q) (gt i m))
  have fr : Away ys b := fun i m => depthFresh (early i m b List.mem_cons_self)
  obtain ⟨a,k,e,z,p,_⟩ := dispatch pos d c h nd len fr
  exact ⟨fun _ m _ q => early _ m _ (List.mem_cons_of_mem _ q),fr,a,k,p,z,e⟩

/-- A common ordered list of replacements. The two children of a call
must use exactly the same table. -/
theorem shared (p : Opens n a b a.leading) (pos : 1 ≤ n)
    (c : Closed a) (h : Trim n a) (z : b.leading = 0)
    (d : xs.Nodup) (l : xs.length = blockLimit n)
    (f : Away xs a) (g : Away xs b) (e : view xs a = .arr u v) :
    ∃ σ, Proper n σ ∧ Protected xs σ ∧
      b = .arr (u.sub (table xs σ)) (v.sub (table xs σ)) := by
  obtain ⟨σ,ok,vis,s⟩ :=
    fill pos p c h z rfl d (by rw [l]; exact leadingBound h) f g
  have pro : Protected xs σ := fun i _ j m => vis i j (g j m)
  rw [simultaneous _ pro,e,sub] at s
  exact ⟨σ,ok,pro,s.symm⟩

/-- One table also suffices in the reverse direction. The call actually
carries the two values a and b. Its hidden inputs may be unused. -/
theorem sharedBack (d : Deriv n Γ t (pack xs (.arr a b)))
    (c : Closed a) (e : Closed b)
    (nd : xs.Nodup) (cost : ∀ i ∈ xs, depth i a ≤ n-1 ∧ depth i b ≤ n-1)
    (f : Protected xs σ) (good : ∀ i ∈ xs, Closed (σ i))
    (fr : ∀ i ∈ ys, Clean (.fresh i) Γ) :
    Deriv n Γ t (pack ys (.arr (a.sub (table xs σ)) (b.sub (table xs σ)))) := by
  have p := deliver d ⟨c,e⟩ nd (fun i m => costLe.mpr (cost i m)) f good
  rw [simultaneous _ f,sub] at p
  exact putBack p fr

end FrontierResearch.Contact
