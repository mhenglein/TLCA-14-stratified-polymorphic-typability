import FrontierResearch.ContactLocalPreserve
import FrontierResearch.ContactLocalSound

namespace FrontierResearch.Contact.Local
open Trial Walk Ty Fixed

/-- A finite tree rejecting every answer is incompatible with even one
witness that fits the current caps. -/
theorem noLoss (pos : 1 ≤ n) (loss : Loss (Local.next n) s)
    (p : Proper n v) (g : Strong n v (erase s)) (h : Within v s) : False := by
  induction loss generalizing v with
  | @close s ys e _ ih =>
    rw [Local.next] at e
    cases a : find [] s with
    | none =>
      have safe := (inspectExact _).mpr (g.safe p)
      have len : (erase s).length = s.length := List.length_map _
      rw [len] at safe
      simp [a,safe] at e
    | some event =>
      obtain ⟨⟨m,d⟩,t,u⟩ := event
      rw [a] at e; cases e
      obtain ⟨perm,c⟩ := chosen a
      have eq : (erase s).Perm (m :: erase t) := perm.map Prod.fst
      obtain ⟨b,f,ans,w,moveEq,pw,gw,_⟩ := respond pos p g eq c
      have old := clearStrong g (lowerBase (erase s))
      have before : Strong n (clear n (base (erase s)) v) (m :: erase t) :=
        fun _ b => old _ (eq.mem_iff.mpr b)
      have caps := clearFit n (base (erase s)) h
      have both := (headFit (s := t) (a := (m,d)) (v := clear n (base (erase s)) v)).mp
        (fun _ b => caps _ (perm.mem_iff.mpr b))
      obtain ⟨y,k,u⟩ := respects c ans before moveEq gw both.1 both.2
      exact ih y (List.mem_filterMap.mpr ⟨b,actionComplete c ans,k⟩) pw
        (by rw [labelErase k]; exact gw) u

theorem complete (pos : 1 ≤ n) (h : Typable n t) : decideTerm n t = true := by
  obtain ⟨s,v,r,p,g⟩ := launchPlan pos h
  obtain ⟨w,pw,gw,cap⟩ := firstFit p g (prices r).1
  rw [decideTerm,r]
  rw [← Bool.not_eq_false]
  intro k
  exact noLoss pos (checked (lost k)) pw (by rw [Local.start,erase_tag]; exact gw) cap

/-- Exact for every finite open or closed input. No time limit or colour
assignment is supplied to the program. -/
theorem exactDecision (pos : 1 ≤ n) (t : Term) :
    decideTerm n t = true ↔ Typable n t := ⟨sound pos,complete pos⟩

theorem failureIff (pos : 1 ≤ n) (r : launch n t = some s) :
    Loss (Local.next n) (Local.start n s) ↔ ¬Typable n t := by
  rw [← exactDecision pos,decideTerm,r]
  constructor
  · intro loss ok; exact loss.excludes (won ok)
  · intro neg; exact checked (lost (Bool.eq_false_iff.mpr neg))

end FrontierResearch.Contact.Local
