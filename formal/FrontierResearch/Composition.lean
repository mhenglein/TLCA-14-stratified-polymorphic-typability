import FrontierResearch.Transport
namespace FrontierResearch
open Ty

theorem Deriv.shift (d : Deriv n Γ t a) (c : Clean (.scope 0) Γ) :
    Deriv n (b :: Γ) t.shift a :=
  d.move c (fun _ _ h => .inl h)

theorem Deriv.discard (d : Deriv n Γ t a) (c : Clean (.scope 0) Γ) :
    Deriv n Γ t.discard (waitFor 1 a) := by
  obtain ⟨x,q⟩ := pickFresh (a :: Γ)
  have e : Clean (.fresh x) Γ := fun b h => q b (List.mem_cons_of_mem a h)
  have p := Deriv.gen e (Deriv.lam (a := .atom x) True.intro (d.shift c))
  rw [close, noClose (q a List.mem_cons_self)] at p
  simpa only [close,if_true,waitFor] using p

theorem commonContext (pos : 1 ≤ n) (h : Typable n t) (v : Typable n u) :
    ∃ Γ a b, Clean (.scope 0) Γ ∧ Deriv n Γ t a ∧ Deriv n Γ u b := by
  obtain ⟨Γ,a,c,d⟩ := h
  obtain ⟨Δ,b,e,f⟩ := v
  exact ⟨_,a,b,leavesClean (max Γ.length Δ.length),
    d.free c pos (Nat.le_max_left _ _), f.free e pos (Nat.le_max_right _ _)⟩

/-- Erasure at the root requires checking both the body and lost argument. -/
theorem erasing (pos : 1 ≤ n) :
    Typable n (.app t.discard u) ↔ Typable n t ∧ Typable n u := by
  constructor
  · intro h; exact ⟨discardBody pos h.function,h.argument⟩
  · rintro ⟨ht,hu⟩
    obtain ⟨Γ,a,b,c,d,q⟩ := commonContext pos ht hu
    exact ⟨_,_,c,.app (.lam (q.closed c) (d.shift c)) q⟩

theorem abstractBody (pos : 1 ≤ n) : Typable n (.lam t) ↔ Typable n t := by
  refine ⟨Typable.body, ?_⟩
  rintro ⟨Γ,a,c,d⟩
  have p := d.free c pos (Nat.le_succ Γ.length)
  rw [leavesEnv, List.replicate_succ] at p
  exact ⟨_,_,leavesClean _,.lam (a := bottom) Nat.zero_lt_one p⟩

/-- A free variable can receive an arbitrary finite list of arguments in reverse order.
The list may contain redexes, and free names may be shared. -/
def call (i : Nat) : List Term → Term
  | [] => .var i
  | t :: ts => .app (call i ts) t

theorem freeCalls (pos : 1 ≤ n) (i : Nat) (ts : List Term) :
    Typable n (call i ts) ↔ ∀ t ∈ ts, Typable n t := by
  constructor
  · induction ts with
    | nil => simp
    | cons t ts h =>
      intro p u mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact p.argument
      · exact h p.function u m
  · intro h
    suffices ∃ k, ∀ a, Closed a → Deriv n (leavesEnv k) (call i ts) a by
      obtain ⟨k,d⟩ := this
      exact ⟨_,_,leavesClean _,d bottom Nat.zero_lt_one⟩
    induction ts with
    | nil =>
      refine ⟨i+1,fun a c => fromLeaf (.var ?_) pos c⟩
      simp [leavesEnv]
    | cons t ts p =>
      obtain ⟨Γ,b,c,d⟩ := h t List.mem_cons_self
      obtain ⟨k,f⟩ := p (fun _ e => h _ (List.mem_cons_of_mem _ e))
      refine ⟨max k Γ.length,fun a cl => ?_⟩
      have q := f (.arr b a) ⟨d.closed c,cl⟩
      have le : (leavesEnv k).length ≤ max k Γ.length := by
        simpa [leavesEnv] using Nat.le_max_left k Γ.length
      exact .app (q.free (leavesClean _) pos le) (d.free c pos (Nat.le_max_right _ _))

theorem freeCall (pos : 1 ≤ n) (i : Nat) :
    Typable n (.app (.var i) t) ↔ Typable n t := by
  simpa [call] using freeCalls pos i [t]

/-- At low orders a lambda always has a rigid fork, whatever its body. -/
theorem dupLamLower (d : Typable n (.app dup (.lam t))) : 2 ≤ n := by
  by_cases le : 2 ≤ n
  · exact le
  exfalso
  obtain ⟨Γ,_,p⟩ := (lowOrders (show n ≤ 1 by omega)).mp d
  obtain ⟨a,_,f,x⟩ := appInv p
  obtain ⟨l,r,rfl,_⟩ := lamInv x
  obtain ⟨_,_,e,h⟩ := lamInv f
  cases e
  obtain ⟨u,v,g,y⟩ := appInv h
  have q := rigid g
  rw [rigid y] at q
  have k := congrArg sizeOf q
  simp at k
  omega

/-- An ignored first parameter makes the threshold independent of the
number of subsequent lambdas. The body may be open or untypable. -/
theorem dupDiscard (n : Nat) (t : Term) :
    Typable n (.app dup t.discard) ↔ 2 ≤ n ∧ Typable n t := by
  constructor
  · intro h
    have lower := dupLamLower h
    exact ⟨lower,discardBody (by omega) h.argument⟩
  · rintro ⟨le,Γ,a,c,d⟩
    have h := waitClosed 1 (d.closed c)
    have v : Deriv n (waitFor 1 a :: Γ) (.var 0) (waitFor 1 a) := .var rfl
    have f := skipCall (r := 0) v le (d.closed c) h
    exact ⟨_,_,c,.app (.lam h (.app f v)) (d.discard c)⟩

end FrontierResearch
