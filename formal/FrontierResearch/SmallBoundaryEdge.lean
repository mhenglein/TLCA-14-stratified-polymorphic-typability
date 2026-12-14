import FrontierResearch.SmallCallsTests
import FrontierResearch.RecallExact

namespace FrontierResearch.SmallBoundary
open Term Ty Shell Switch SmallCalls

/-- Two s-1-argument calls sharing a supplier of arity s = j+2. -/
def twice (j : Nat) := trail j (Recall.body (j+1))
def wrapCall (j : Nat) (t : Term) := trail j (hold (j+1) t)
def answer (j : Nat) := wrapCall j (wrapCall j ident)

theorem notationEq (j : Nat) (t : Term) :
    feed j t (fun _ => ident) = trail j t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [feed,ih,TransferBound.trailPlus t j 1]
    rfl

theorem insert (j : Nat) (p : Inline (j+1) 0 Nat.pred t u) :
    Inline (j+1) 0 Nat.pred (trail j (.app (.var 0) t)) (wrapCall j u) := by
  rw [wrapCall,← notationEq,← notationEq]
  exact .hit (by omega) (by omega) p (fun _ => .lam (.var (h := 0) (by decide)))

theorem matched (j : Nat) :
    Inline (j+1) 0 Nat.pred (twice j) (answer j) :=
  insert j (insert j (.lam (.var (h := 0) (by decide))))

theorem fail (e : n ≤ j+2) : ¬ Typable n (.app (.lam (twice j)) (first (j+1))) := by
  rintro ⟨Γ,_,c,h⟩
  obtain ⟨_,p⟩ := normalize h c
  obtain ⟨_,_,_,_,g,_,_,_⟩ := p.decompose
  cases g with
  | app f x =>
    obtain ⟨_,w⟩ := Relay.bodyAt f
    obtain ⟨_,d⟩ := Only.trailBase j w.forget
    exact Recall.reject (Recall.fail (k := j+1) (d := j+1) e (by omega))
      ⟨_,_,pruneClean c,.app (.lam (x.forget.closed (pruneClean c)) d) x.forget⟩

theorem wrap (j : Nat) (d : Deriv n [] t a) :
    ∃ b, Deriv n [] (wrapCall j t) b := by
  have g : Clean (.scope 0) [] := by simp [Clean]
  have f := typeHold (j+1) d g (selectorClosed 0)
  suffices ∀ (l : Nat) v, Deriv n [] v (arrows (selector 0) (l+1) a) →
      ∃ b, Deriv n [] (trail l v) b from this j _ f
  intro l
  induction l with
  | zero => exact fun _ z => ⟨_,z⟩
  | succ _ ih => exact fun _ z => ih _ (.app z (projectionType 0 n))

theorem sharp (n j : Nat) :
    Typable n (answer j) ∧
    (Typable n (.app (.lam (twice j)) (first (j+1))) ↔ j+3 ≤ n) := by
  obtain ⟨_,d⟩ := wrap j (projectionType 0 n)
  obtain ⟨_,w⟩ := wrap j d
  have a : Typable n (answer j) := ⟨[],_,by simp [Clean],w⟩
  exact ⟨a,fun t => Nat.lt_of_not_ge (fun le => fail le t),
    fun le => (SmallCalls.exact (matched j) le .hole).mpr a⟩

end FrontierResearch.SmallBoundary
