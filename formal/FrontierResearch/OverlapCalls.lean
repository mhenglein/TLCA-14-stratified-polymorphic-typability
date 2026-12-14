import FrontierResearch.OverlapRow

namespace FrontierResearch.Overlap
open Term Ty Word Difference

/-- Copy v into the first input of one call to slot r. -/
inductive Copy : Nat → Term → Term → Term → Prop where
  | here : Copy r v (.app (.var r) w) (.app (.var r) v)
  | fn : Copy r v f g → Copy r v (.app f u) (.app g u)
  | arg : Copy r v t s → Copy r v (.app u t) (.app u s)
  | under : Copy (r+1) v.shift t s → Copy r v (.lam t) (.lam s)

theorem copyAt (z : Copy r v t s) (w : Deriv n Δ t a)
    (c : Clean (.scope 0) Δ) (e : Δ[r]? = some p) (l : Locked n p)
    (d : Deriv n Δ v p.input) : Deriv n Δ s a := by
  induction w generalizing r v s with
  | var => cases z
  | lam cl _ ih =>
    cases z with
    | under q => exact .lam cl (ih q (List.forall_mem_cons.mpr ⟨cl,c⟩) e (d.shift c))
  | app f x u y =>
    cases z with
    | here =>
      rw [← sameInput f c e l] at d
      exact .app f d
    | fn q => exact .app (u q c e d) x
    | arg q => exact .app f (y q c e d)
  | gen fr _ ih => exact .gen fr (ih z c e d)
  | inst _ k b ih => exact .inst (ih z c e d) k b

theorem Inputs.lock (v : Inputs n m u Γ a) (h : r < m) (f : Long n (u r)) :
    Locked n (a r) := by
  obtain ⟨_,_,le,s⟩ := f
  obtain ⟨_,d⟩ := v.atSlot r h
  obtain ⟨_,p⟩ := run v.clean v.trim d s
  exact (firstLocked p.forget v.clean le).2

def lift (m : Nat) (t : Term) := t.ren (fun i => m+i)

theorem Inputs.supplier (v : Inputs n m u Γ a) (h : i < m) :
    Deriv n (env m a Γ) (lift m (u i)) (a i) := by
  obtain ⟨_,w⟩ := v.atSlot i h
  apply w.forget.move v.clean
  intro j z e
  exact .inl (by simp [env,List.getElem?_append_right,e])

/-- Witness for the extra arrow needed beyond d ignored inputs. -/
def LongEnough (d : Nat) (t : Term) :=
  ∃ w, Relay.Run t w ∧ d+1 ≤ arity w

theorem Inputs.long (v : Inputs n m u Γ a) (h : i < m) (f : LongEnough d (u i)) :
    d+1 ≤ (a i).rightLen := by
  obtain ⟨_,s,l⟩ := f
  obtain ⟨_,w⟩ := v.atSlot i h
  exact Nat.le_trans l (Grow.exposed s w.forget v.clean)

end FrontierResearch.Overlap
