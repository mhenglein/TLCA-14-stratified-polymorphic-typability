import FrontierResearch.ContactCutBoard

namespace FrontierResearch.Contact.Cut
open Ty Timing

/-- Pending jobs and posted messages conserve every pair of prices.
The second conclusion carries an inspection bound back through the jobs. -/
theorem jobs (pos : 1 ≤ n) (p : Proper n v) (h : Strong n v s) (g : Plans n v q)
    (a : Plain s) (size : ∀ c d, points c d s + pending c d q = Walk.bill c d t)
    (time : load q + Walk.tightBound n t < k) :
    Walk.run n k q s = true ∧ ∀ x, Walk.ends s k x = true := by
  induction k generalizing v q s with
  | zero => omega
  | succ k ih =>
    cases q with
    | nil =>
      obtain ⟨w,pw,hw,b⟩ := small pos p h a (t := t)
        (fun c d => by have := size c d; omega)
      exact contacts pos (k+1) (by omega) pw hw
    | cons j q =>
      let P := fun r b => ∃ w, Proper n w ∧ Plans n w r ∧ Strong n w b ∧ load r < load (j :: q)
      have next : Shorter n (j :: q) P := fun w _ _ c f u e => ⟨w,c,f,u,e⟩
      obtain ⟨r,b,st,w,c,f,u,e⟩ := anyJob pos p h g next (List.Perm.refl _)
      obtain ⟨ok,all⟩ := ih c u f (stepPlain a st)
        (fun i j => (stepBound st i j).trans (size _ _)) (by omega)
      have paths : ∀ x, Walk.ends s (k+1) x = true := fun x => endsBack st (all (up x))
      have guard := readyPaths (h.safe p) paths
      refine ⟨?_,paths⟩
      rw [Walk.run,Bool.and_eq_true]
      exact ⟨guard,by simp only [Walk.entered.mpr st]; exact ok⟩

theorem timed (pos : 1 ≤ n) (h : Typable n t) (le : Walk.tightCutoff n t ≤ k) :
    Walk.detect n k t = true := by
  obtain ⟨v,p,g⟩ := typablePlan h
  exact (jobs (t := t) (s := []) (k := k) pos p (by simp [Strong]) g (by simp [Plain])
    (by simp [points,pending,initial,jobBill]) (by
      simp only [load,initial,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,loadJob]
      unfold Walk.tightCutoff at le
      omega)).1

end FrontierResearch.Contact.Cut
