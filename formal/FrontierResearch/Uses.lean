import FrontierResearch.Rigidity

namespace FrontierResearch
open Ty

/-- Syntactic occurrence of i i, adjusting de Bruijn indices under binders. -/
inductive SelfCall : Nat → Term → Prop where
  | here : SelfCall i (.app (.var i) (.var i))
  | left : SelfCall i f → SelfCall i (.app f a)
  | right : SelfCall i a → SelfCall i (.app f a)
  | under : SelfCall (i+1) b → SelfCall i (.lam b)

theorem SelfCall.changes (s : SelfCall i t) (h : Deriv n Γ t b)
    (c : Clean (.scope 0) Γ) (e : Γ[i]? = some a) : ¬ Locked n a := by
  induction h generalizing i with
  | var => cases s
  | lam cl _ ih =>
    cases s with
    | under q =>
      refine ih q ?_ (by exact e)
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact cl
      · exact c _ hv
  | app f t l r =>
    cases s with
    | here => exact selfNeedsChange (.app f t) c e
    | left q => exact l q c e
    | right q => exact r q c e
  | gen _ _ ih | inst _ _ _ ih => exact ih s c e

/-- A requirement on the first argument of an abstraction. -/
def Demands (n : Nat) : Ty → Prop
  | .all b => Demands n b
  | .arr a _ => ¬ Locked n a
  | _ => False

theorem Demands.close (h : Demands n t) : Demands n (t.close x d) := by
  induction t generalizing d with
  | all _ ih => exact ih (d := d+1) h
  | arr a _ => exact fun l => h ((lockedClose a).mp l)
  | atom | ref => contradiction

theorem Demands.openAt (h : Demands n t) (c : Closed u) : Demands n (Ty.openAt u d t) := by
  induction t generalizing d with
  | all _ ih => exact ih (d := d+1) h
  | arr a _ => exact fun l => h (lockedOpenBack a c l)
  | atom | ref => contradiction

theorem SelfCall.demands (s : SelfCall 0 t) (h : Deriv n Γ (.lam t) b)
    (c : Clean (.scope 0) Γ) : Demands n b := by
  generalize eq : Term.lam t = v at h
  induction h with
  | var | app => cases eq
  | lam cl sub =>
    cases eq
    refine s.changes sub ?_ rfl
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact cl
    · exact c _ hv
  | gen _ _ ih => exact (ih c eq).close
  | @inst _ _ b _ _ _ cl ih => exact Demands.openAt (t := b) (ih c eq) cl

end FrontierResearch
