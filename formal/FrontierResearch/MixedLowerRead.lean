import FrontierResearch.MixedLowerPresent

namespace FrontierResearch.MixedLower
open Term Ty Span Shell MixedLock

theorem extract {t : Tree m} {a : Fin m → Ty}
    (h : ∀ i, Present (witness n (a i))) (u : ∀ i, Γ[i.val+o]? = some (a i))
    (c : Clean (.scope 0) Γ) (g : TrimEnv n Γ) (v : Reduced n Γ (t.term o) b q) :
    Read n (fun i => witness n (a i)) t (witness n b) := by
  generalize eq : t.term o = r at v
  induction v generalizing o t with
  | var v =>
    cases t with
    | slot i =>
      cases eq
      rw [u i] at v
      cases v
      exact .slot (valid (g _ (List.mem_of_getElem? (u i)))) (Link.refl _ _)
    | _ => cases eq
  | @lam x Δ _ _ _ cx tx w ih =>
    cases t with
    | later t =>
      cases eq
      have tr := (Reduced.lam cx tx w).trim g
      have au : ∀ i, (x :: Δ)[i.val+(o+1)]? = some (a i) :=
        fun i => by rw [← Nat.add_assoc]; exact u i
      refine .later (valid tr)
        (ih au (List.forall_mem_cons.mpr ⟨cx,c⟩) (List.forall_mem_cons.mpr ⟨tx,g⟩) rfl) ?_
      rw [arrow ((Deriv.lam cx w.forget).closed c) tr]
      exact Link.refl _ _
    | _ => cases eq
  | app f w ihf ihw =>
    cases t with
    | join f' b =>
      cases eq
      have q := ihw (t := b) u c g rfl
      refine .join (valid (f.trim g).2) (ihf u c g rfl) q ?_ (call (f.trim g) (q.tall h))
      rw [arrow (f.forget.closed c) (f.trim g)]
      exact Link.refl _ _
    | _ => cases eq
  | gen fr e v ih =>
    cases eq
    have tr := (Reduced.gen fr e v).trim g
    exact (ih u c g rfl).change (close (v.forget.closed c) tr) (valid tr)
  | inst v z cu tu ih =>
    cases eq
    have w := ih (t := t) u c g rfl
    exact w.change (opening (v.forget.closed c) (v.trim g) (w.tall h) cu tu)
      (valid ((Reduced.inst v z cu tu).trim g))

theorem necessary {ts : List (Tree m)} {r : Nat → Nat} (l : ∀ i, i < m → n ≤ r i+1)
    (v : Typable n (MixedPair.listTerm r ts)) : Possible n r ts := by
  obtain ⟨Γ,a,z,p,x,w⟩ := Overlap.unpack (m := m) (u := fun i => first (r i))
    (b := .lam (collect ts)) v
  have h : ∀ i : Fin m, (witness n (a i.val)).hit 0 (r i.val) := by
    intro i
    obtain ⟨_,d⟩ := x.atSlot i.val i.isLt
    exact ⟨l _ i.isLt,TailDemand.clear (j := 0) d⟩
  refine ⟨fun i => witness n (a i.val),fun i => ?_,fun t e => ?_⟩
  · exact ⟨valid (x.allTrim _ (List.mem_of_getElem? (Word.lookup i.isLt))),h i⟩
  · obtain ⟨_,_,d⟩ := Overlap.common (.see .start (Overlap.listed e)) x w
    exact ⟨_,extract (a := fun i : Fin m => a i.val) (o := 0) (t := t)
      (fun i => ⟨_,_,h i⟩) (fun i => Word.lookup i.isLt) x.allClean x.allTrim d⟩

end FrontierResearch.MixedLower
