import FrontierResearch.TailDemandProjection

namespace FrontierResearch.TailDemand
open Term Ty Shell Span Overlap

def SlotsAt (n k o : Nat) (a : Fin m → Ty) (Γ : List Ty) :=
  ∀ i, Γ[i.val+o]? = some (a i) ∧ Deriv n Γ (first k) (a i)

theorem height {t : Tree m} {a : Fin m → Ty} (l : n ≤ k+1) (u : SlotsAt n k o a Γ) (c : Clean (.scope 0) Γ)
    (v : Deriv n Γ (Tree.term o t) b) : k+1 ≤ b.rightLen := by
  have x : Given n k o (fun i => (a i).rightLen) Γ :=
    fun i => ⟨_,(u i).1,(u i).2,rfl⟩
  exact tall x c (measure (t := t) l x c v)

/-- Read the directed comparisons, retaining different instances
at distinct occurrences of the same slot. -/
theorem extract {t : Tree m} {a : Fin m → Ty}
    (l : n ≤ k+1) (u : SlotsAt n k o a Γ) (c : Clean (.scope 0) Γ)
    (g : TrimEnv n Γ) (v : Reduced n Γ (t.term o) b q) :
    Read n k (fun i => witness n k (a i)) t (witness n k b) := by
  generalize eq : t.term o = r at v
  induction v generalizing o t with
  | var v =>
    cases t with
    | slot i =>
      cases eq
      obtain ⟨e,d⟩ := u i
      rw [e] at v
      cases v
      have z := Grow.exposed (.refl _) d c
      rw [Redirect.arityFirst] at z
      exact .slot (long z) (Link.refl _ _)
    | _ => cases eq
  | @lam x Δ _ _ _ cx tx w ih =>
    cases t with
    | later t =>
      cases eq
      have cu : Clean (.scope 0) (x :: Δ) := List.forall_mem_cons.mpr ⟨cx,c⟩
      have au : SlotsAt n k (o+1) a (x :: Δ) :=
        fun i => ⟨by rw [← Nat.add_assoc]; exact (u i).1, ManyCalls.lift (u i).2 c x⟩
      have z := height (t := t) l au cu w.forget
      have h := (Reduced.lam cx tx w).trim g
      refine .later (long (Nat.le_trans z (Nat.le_succ _)))
        (ih au cu (List.forall_mem_cons.mpr ⟨tx,g⟩) rfl) ?_
      rw [arrow (Deriv.lam cx w.forget |>.closed c) h]
      exact .refl _ _
    | _ => cases eq
  | app f w ihf ihw =>
    cases t with
    | join f' b =>
      cases eq
      have z := height (t := .join f' b) l u c (Deriv.app f.forget w.forget)
      refine .join (long z) (ihf u c g rfl) (ihw u c g rfl) ?_
        (fun p => sendInput p (f.trim g) (Nat.le_trans l (height (t := b) l u c w.forget)))
      rw [arrow (f.forget.closed c) (f.trim g)]
      exact .refl _ _
    | _ => cases eq
  | gen fr e v ih =>
    cases eq
    exact (ih u c g rfl).change (close (v.forget.closed c) ((Reduced.gen fr e v).trim g) _)
      (long (height (t := t) l u c (Reduced.gen fr e v).forget))
  | @inst _ _ b _ e cost cu tu ih =>
    cases eq
    exact (ih u c g rfl).change
      (opening (e.forget.closed c) (e.trim g) (Nat.le_trans l (height (b := .all b) (t := t) l u c e.forget)) cu tu _)
      (long (height (t := t) l u c (Reduced.inst e cost cu tu).forget))

theorem necessary {ts : List (Tree m)} (l : n ≤ k+1) (v : Typable n (program k ts)) :
    Possible n k ts := by
  obtain ⟨Γ,a,z,p,x,w⟩ := Overlap.unpack (m := m) (u := fun _ => first k)
    (b := .lam (collect ts)) v
  have s : SlotsAt n k 0 (fun i : Fin m => a i.val) (Word.env m a Γ) := by
    intro i
    have d := x.supplier i.isLt
    rw [Overlap.lift,firstRen] at d
    exact ⟨Word.lookup i.isLt,d⟩
  refine ⟨fun i => witness n k (a i.val),fun i => ?_,fun t h => ?_⟩
  · obtain ⟨_,d⟩ := x.atSlot i.val i.isLt
    have len := Tail.arityLE d
    rw [Redirect.arityFirst] at len
    exact ⟨long len,clear (j := 0) d⟩
  · obtain ⟨_,_,d⟩ := LateCall.readAt (ts := ts) ⟨x,z,p,w⟩ (.entry h)
    exact ⟨_,extract l s x.allClean x.allTrim d⟩

end FrontierResearch.TailDemand
