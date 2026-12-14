import FrontierResearch.SpanTree

namespace FrontierResearch.Span
open Term Ty Relay Difference Grow

/-- Below n arrows, opening cannot change the number of result
arrows. In particular an actual delay adds its full length. -/
theorem delayed (p : Delay i j t) (d : Deriv n Γ t b) (e : Γ[i]? = some a)
    (z : n ≤ a.rightLen) : b.rightLen = a.rightLen + j := by
  induction d generalizing i j with
  | var v => cases p; rw [v] at e; cases e; rfl
  | app => cases p
  | lam _ _ ih =>
    cases p with
    | later q => rw [rightLen,ih q (by exact e)]; rfl
  | gen _ _ ih => rw [rightLen,lenClose,ih p e]
  | @inst _ _ b u _ le _ ih =>
    have r : b.rightLen = a.rightLen + j := ih p e
    rw [deepEnd b (by omega),r]

/-- At a projection exposed by any number of steps, using a
long enough input fixes the difference of right path lengths. -/
theorem exposedFirst (s : Run f (first k)) (c : Clean (.scope 0) Γ)
    (d : Deriv n Γ f (.arr a b)) (z : n ≤ a.rightLen) :
    b.rightLen = a.rightLen + k := by
  obtain ⟨_,p⟩ := s
  generalize e : first k = y at p
  induction p generalizing Γ a b with
  | nil =>
    rw [← e] at d
    obtain ⟨_,q⟩ := normalize d c
    rw [Ty.prune] at q
    obtain ⟨_,w⟩ := bodyAt q
    have r := delayed (delaySpec 0 k) w.forget (a := prune n some a) rfl
      (by rwa [pruneLength])
    rwa [pruneLength,pruneLength] at r
  | cons step _ ih =>
    obtain ⟨_,q⟩ := normalize d c
    rw [Ty.prune] at q
    have r := ih (pruneClean c) (q.contract (pruneClean c) step)
      (by rwa [pruneLength]) e
    rwa [pruneLength,pruneLength] at r

/-- All source slots are available at the same assumptions as
the supplied projections, even under additional binders. -/
def Given (n k o : Nat) (h : Fin m → Nat) (Γ : List Ty) :=
  ∀ i, ∃ a, Γ[i.val+o]? = some a ∧ Deriv n Γ (first k) a ∧ a.rightLen = h i

theorem Given.under (g : Given n k o h Γ) (c : Clean (.scope 0) Γ) (b : Ty) :
    Given n k (o+1) h (b :: Γ) := by
  intro i
  obtain ⟨a,e,p,q⟩ := g i
  exact ⟨a,e,ManyCalls.lift p c b,q⟩

theorem Given.long (g : Given n k o h Γ) (c : Clean (.scope 0) Γ) (i) : k+1 ≤ h i := by
  obtain ⟨_,_,p,r⟩ := g i
  rw [← r]
  have q := exposed (.refl _) p c
  rwa [Redirect.arityFirst] at q

theorem Given.fill {h : Fin m → Nat} {t : Tree m} (g : Given n k o h Γ) (c : Clean (.scope 0) Γ)
    (d : Deriv n Γ (Tree.term o t) b) : Deriv n Γ (Tree.filled k t) b := by
  generalize e : Tree.term o t = y at d
  induction d generalizing t o with
  | var v =>
    cases t with
    | slot i =>
      cases e
      obtain ⟨_,f,p,_⟩ := g i
      rw [f] at v
      cases v
      exact p
    | _ => cases e
  | lam cl _ ih =>
    cases t with
    | later a =>
      cases e
      exact .lam cl (ih (g.under c _) (List.forall_mem_cons.mpr ⟨cl,c⟩) rfl)
    | _ => cases e
  | app _ _ l r =>
    cases t with
    | join f a => cases e; exact .app (l g c rfl) (r g c rfl)
    | _ => cases e
  | gen fr _ ih => exact .gen fr (ih g c e)
  | inst _ le cl ih => exact .inst (ih g c e) le cl

end FrontierResearch.Span
