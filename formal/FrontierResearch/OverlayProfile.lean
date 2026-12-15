import FrontierResearch.SmallCallsGuard
import FrontierResearch.OverlapStable

namespace FrontierResearch.Overlay
open Term Ty Only Relay

/-- Interfaces in the proof of correctness. None occur in the graph rules. -/
structure Ready (n : Nat) (Γ : List Ty) : Prop where
  clean : Clean (.scope 0) Γ
  trim : TrimEnv n Γ

theorem Ready.cons (h : Ready n Γ) (c : Closed a) (m : Trim n a) :
    Ready n (a::Γ) :=
  ⟨List.forall_mem_cons.mpr ⟨c,h.clean⟩,List.forall_mem_cons.mpr ⟨m,h.trim⟩⟩

theorem ready (n : Nat) (h : Clean (.scope 0) Γ) : Ready n (pruneEnv n Γ) := by
  refine ⟨pruneClean h,?_⟩
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact pruned _

theorem again (c : Ready n Γ) (m : Trim n a) (d : Deriv n Γ t a) :
    ∃ q, Reduced n Γ t a q :=
  Overlap.stable c.clean c.trim m d

theorem run (c : Ready n Γ) (m : Trim n a) (d : Deriv n Γ t a)
    (s : Run t u) : Deriv n Γ u a := by
  obtain ⟨_,s⟩ := s
  obtain ⟨_,p⟩ := again c m d
  obtain ⟨_,z⟩ := Overlap.run c.clean c.trim p s
  exact z.forget

/-- Equality at each fixed trimmed interface. Stronger than equal verdicts. -/
def Equal (n : Nat) (t u : Term) :=
  ∀ ⦃Γ a⦄, Ready n Γ → Trim n a → (Deriv n Γ t a ↔ Deriv n Γ u a)

theorem liftOne (e : ∀ ⦃Γ a⦄, Ready n Γ → Trim n a → Deriv n Γ t a → Deriv n Γ u a)
    (f : Context) (c : Ready n Γ) (w : Reduced n Γ (f.fill t) a q) :
    Deriv n Γ (f.fill u) a := by
  generalize eq : f.fill t = r at w
  induction w generalizing f with
  | var v =>
    cases f with
    | hole => cases eq; exact e c (c.trim _ (List.mem_of_getElem? v)) (.var v)
    | _ => cases eq
  | lam cl m d ih =>
    cases f with
    | hole => cases eq; exact e c ((Reduced.lam cl m d).trim c.trim) (.lam cl d.forget)
    | lam f => cases eq; exact .lam cl (ih f (c.cons cl m) rfl)
    | _ => cases eq
  | app x y l r =>
    cases f with
    | hole => cases eq; exact e c ((Reduced.app x y).trim c.trim) (.app x.forget y.forget)
    | fn f _ => cases eq; exact .app (l f c rfl) y.forget
    | arg _ f => cases eq; exact .app x.forget (r f c rfl)
    | _ => cases eq
  | gen fr _ _ ih => exact .gen fr (ih f c eq)
  | inst _ l cl _ ih => exact .inst (ih f c eq) l cl

theorem Equal.frame (e : Equal n t u) (f : Context) : Equal n (f.fill t) (f.fill u) := by
  intro Γ a c m
  constructor
  · intro d
    obtain ⟨_,w⟩ := again c m d
    exact liftOne (fun _ _ z h => (e z h).mp) f c w
  · intro d
    obtain ⟨_,w⟩ := again c m d
    exact liftOne (fun _ _ z h => (e z h).mpr) f c w

theorem Equal.same (e : Equal n t u) : SameAt n t u := by
  intro f
  constructor
  · rintro ⟨Γ,_,c,d⟩
    obtain ⟨_,w⟩ := normalize d c
    exact ⟨_,_,pruneClean c,(e.frame f (ready n c) (pruned _)).mp w.forget⟩
  · rintro ⟨Γ,_,c,d⟩
    obtain ⟨_,w⟩ := normalize d c
    exact ⟨_,_,pruneClean c,(e.frame f (ready n c) (pruned _)).mpr w.forget⟩

end FrontierResearch.Overlay
