import FrontierResearch.ContactAddress
import FrontierResearch.ContactTiming

namespace FrontierResearch.Contact.Local
open Ty Timing Walk

theorem back (a : prepare n k q s = some b) (f : Finishes n [] b) : Finishes n q s := by
  induction k generalizing s q with
  | zero => cases q <;> cases a; exact f
  | succ k ih =>
    cases q with
    | nil => cases a; exact f
    | cons j q =>
      rw [prepare] at a
      split at a
      · contradiction
      · rename_i e
        exact .enter (.refl _) (lotSize _ _) (lotSize _ _) (entered.mp e) (ih a)

theorem output (a : prepare n k q s = some b) (p : Plain s) :
    Plain b ∧ ∀ i j, points i j b = points i j s + pending i j q := by
  induction k generalizing s q with
  | zero => cases q <;> cases a; exact ⟨p,by simp [pending]⟩
  | succ k ih =>
    cases q with
    | nil => cases a; exact ⟨p,by simp [pending]⟩
    | cons j q =>
      rw [prepare] at a
      split at a
      · contradiction
      · rename_i e
        have st := entered.mp e
        obtain ⟨h,c⟩ := ih a (stepPlain p st)
        exact ⟨h,fun i j => (c i j).trans (stepBound st _ _)⟩

theorem prices (a : launch n t = some s) :
    Plain s ∧ ∀ i j, points i j s = bill i j t := by
  obtain ⟨p,h⟩ := output a (by simp [Plain])
  exact ⟨p,by simpa [points,pending,initial,jobBill] using h⟩

theorem preparePlan (pos : 1 ≤ n) (le : load q ≤ k)
    (p : Proper n v) (g : Plans n v q) (h : Strong n v s) :
    ∃ b w, prepare n k q s = some b ∧ Proper n w ∧ Strong n w b := by
  induction k generalizing q s v with
  | zero =>
    cases q with
    | nil => exact ⟨s,v,rfl,p,h⟩
    | cons j q =>
      obtain ⟨_,t,_⟩ := j
      cases t <;> simp only [loadCons,loadJob,nodes] at le <;> omega
  | succ k ih =>
    cases q with
    | nil => exact ⟨s,v,rfl,p,h⟩
    | cons j q =>
      let P := fun r b => ∃ w, Proper n w ∧ Plans n w r ∧ Strong n w b ∧ load r < load (j :: q)
      have next : Shorter n (j :: q) P := fun w _ _ c f u e => ⟨w,c,f,u,e⟩
      obtain ⟨r,b,st,w,c,f,u,e⟩ := anyJob pos p h g next (List.Perm.refl _)
      rw [prepare,entered.mpr st]
      exact ih (by omega) c f u

theorem launchPlan (pos : 1 ≤ n) (h : Typable n t) :
    ∃ s v, launch n t = some s ∧ Proper n v ∧ Strong n v s := by
  obtain ⟨v,p,g⟩ := typablePlan h
  exact preparePlan pos (by simp [load,loadJob,initial]) p g (by simp [Strong])

end FrontierResearch.Contact.Local
