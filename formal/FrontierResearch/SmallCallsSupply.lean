import FrontierResearch.SmallCallsRead

namespace FrontierResearch.SmallCalls
open Term Ty Shell Relay Only

theorem waitNames (k d x : Nat) : ((waitFor k (.atom 0)).close 0 d).ok (.fresh x) := by
  induction k generalizing d with
  | zero => simp [waitFor,close,ok,Guard.refOK]
  | succ k ih => exact ⟨True.intro,ih (d+1)⟩

theorem names (k x : Nat) : (selector k).ok (.fresh x) := by
  exact ⟨by simp [close,ok,Guard.down,Guard.refOK],waitNames k 0 x⟩

/-- Restore one common assumption while preserving each intervening
binder, even when it occurs in a call or one of its inputs. -/
structure Insert (k i : Nat) (ρ : Nat → Nat) (Γ Δ : List Ty) : Prop where
  here : Δ[i]? = some (selector k)
  keep : ∀ j, j ≠ i → ∀ b, Γ[ρ j]? = some b → Δ[j]? = some b
  fresh : ∀ x, Clean (.fresh x) Γ → Clean (.fresh x) Δ

theorem base (Γ : List Ty) (k : Nat) :
    Insert k 0 Nat.pred Γ (selector k :: Γ) := by
  refine ⟨rfl,?_,?_⟩
  · intro j e b g
    cases j with
    | zero => exact (e rfl).elim
    | succ => exact g
  · exact fun x h => List.forall_mem_cons.mpr ⟨names k x,h⟩

theorem Insert.under (p : Insert k i ρ Γ Δ) :
    Insert k (i+1) (liftIndex ρ) (v::Γ) (v::Δ) := by
  refine ⟨p.here,?_,?_⟩
  · intro j e b g
    cases j with
    | zero => exact g
    | succ j => exact p.keep _ (fun z => e (congrArg Nat.succ z)) _ g
  · intro x f
    obtain ⟨g,h⟩ := List.forall_mem_cons.mp f
    exact List.forall_mem_cons.mpr ⟨g,p.fresh x h⟩

theorem Insert.finish (p : Insert k i ρ Γ Δ) (g : Closes n Γ a b j)
    (d : Deriv n Δ t a) : Deriv n Δ t b := by
  induction g with
  | nil => exact d
  | step f _ _ ih => exact .gen (p.fresh _ f) ih

/-- Start the selector at the type of the first input. Each skipped
input specializes just its own domain. -/
theorem supply {v : Fin j → Term} (q : Δ[i]? = some (selector k)) (e : j ≤ k)
    (le : k+2 ≤ n) (c : Clean (.scope 0) Δ) (w : Deriv n Δ t a)
    (args : ∀ l, ∃ b, Deriv n Δ (v l) b) :
    Deriv n Δ (feed j (.app (.var i) t) v) (waitFor (k-j) a) := by
  induction j with
  | zero => exact .app (startCall (.var q) le (w.closed c)) w
  | succ j ih =>
    have h := ih (v := fun i => v i.castSucc) (by omega) (fun l => args _)
    rw [show k-j = k-(j+1)+1 by omega] at h
    obtain ⟨_,d⟩ := args (Fin.last j)
    exact .app (skipCall h (by omega) (w.closed c) (d.closed c)) d

end FrontierResearch.SmallCalls
