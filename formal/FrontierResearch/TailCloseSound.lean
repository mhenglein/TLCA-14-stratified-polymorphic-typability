import FrontierResearch.TailCloseForest

namespace FrontierResearch.TailClose
open Span TailDemand

theorem transport {a : Assignment} {r : Rule} (h : (a r.high).Long k) (g : r.gap ≤ k+1)
    (p : r.agree n a) (e : r.kind = .input → (a r.high).hit 0) :
    (a r.high).height = (a r.low).height + r.gap ∧
    (∀ d, r.Up n d → (a r.low).hit d → (a r.high).hit (r.gap+d)) ∧
    (∀ d, r.Down n d → (a r.high).hit (r.gap+d) → (a r.low).hit d) := by
  have z := p e
  have l := h.1
  unfold Rule.Up Rule.Down
  split at z
  next u =>
    have := z.eq
    simp only [Series.drop] at this
    exact ⟨by omega,fun d t => z.back d (t.resolve_left (fun f => f u)),fun d _ => z.send d⟩
  next u =>
    have := z.eq
    simp only [Series.drop] at this
    exact ⟨by omega,fun d _ => z.send d,fun d t => z.back d (t.resolve_left u)⟩

theorem reached {a : Assignment} (u : Inside k N rs)
    (l : ∀ i, (a i).Long k) (g : ∀ i, i < m → (a i).hit 0)
    (v : Fits n a rs) (p : Reach n m B rs i d) : (a i).hit d := by
  induction p with
  | seed x => exact g _ x
  | up h _ t _ _ e w =>
    exact (transport (l _) (u _ h).2.2 (v _ h) e).2.1 _ t w
  | down h _ t _ _ e w =>
    exact (transport (l _) (u _ h).2.2 (v _ h) e).2.2 _ t w

theorem sound (u : Inside k N rs) (p : Match n m k rs) :
    Span.Quiet (active n m B N rs) := by
  obtain ⟨a,l,g,v⟩ := p
  have z : ∀ i j d, active n m B N rs i j d → (a i.val).height = (a j.val).height + d := by
    rintro i j d ⟨r,h,c,e,f,rfl⟩
    rw [e,f]
    exact (transport (l _) (u _ h).2.2 (v _ h) (fun x => reached u l g v (c x))).1
  intro i d w
  have := w.count (h := fun i => (a i.val).height) z
  omega

end FrontierResearch.TailClose
