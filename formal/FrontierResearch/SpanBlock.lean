import FrontierResearch.SpanMeasure

namespace FrontierResearch.Span
open Term Ty Word Difference Grow

/-- Occurrence at a specified binder depth. Extra variables
introduced between here and the block are skipped by the tree. -/
inductive Site (t : Tree m) : Nat → Term → Prop where
  | here : u = t.term d → Site t d u
  | fn : Site t d f → Site t d (.app f a)
  | arg : Site t d a → Site t d (.app f a)
  | under : Site t (d+1) u → Site t d (.lam u)

theorem atSite {h : Fin m → Nat} {t : Tree m} (l : n ≤ k+1) (g : Given n k o h Γ)
    (c : Clean (.scope 0) Γ) (d : Deriv n Γ u b) (v : Site t o u) : t.Fits k h := by
  induction d generalizing o with
  | gen _ _ ih | inst _ _ _ ih => exact ih g c v
  | var e =>
    cases v with
    | here z => exact (measure l g c (z ▸ Deriv.var e)).1
  | lam cl w ih =>
    cases v with
    | here z => exact (measure l g c (z ▸ Deriv.lam cl w)).1
    | under p => exact ih (g.under c _) (List.forall_mem_cons.mpr ⟨cl,c⟩) p
  | app x y a b =>
    cases v with
    | here z => exact (measure l g c (z ▸ Deriv.app x y)).1
    | fn p => exact a g c p
    | arg p => exact b g c p

theorem Given.pruned (g : Given n k o h Γ) (c : Clean (.scope 0) Γ) :
    Given n k o h (pruneEnv n Γ) := by
  intro i
  obtain ⟨a,e,v,p⟩ := g i
  obtain ⟨_,w⟩ := normalize v c
  exact ⟨_,by simp [pruneEnv,e],w.forget,by rw [pruneLength,p]⟩

theorem after {h : Fin m → Nat} {t : Tree m} (l : n ≤ k+1) (g : Given n k o h Γ)
    (c : Clean (.scope 0) Γ) (d : Deriv n Γ u b) (s : Steps j u w) (v : Site t o w) :
    t.Fits k h := by
  induction s generalizing Γ b with
  | nil => exact atSite l g c d v
  | cons e _ ih =>
    obtain ⟨_,r⟩ := normalize d c
    exact ih (g.pruned c) (pruneClean c) (r.contract (pruneClean c) e) v

theorem extend (d : Deriv n Γ (first k) a) (c : Clean (.scope 0) Γ)
    (w : Clean (.scope 0) vs) : Deriv n (vs ++ Γ) (first k) a := by
  induction vs with
  | nil => exact d
  | cons b vs ih =>
    have u := (List.forall_mem_cons.mp w).2
    exact ManyCalls.lift (ih u) (List.forall_mem_append.mpr ⟨u,c⟩) b

/-- One set of lengths must work in every further reduct of the
body. The reducts and paths used at different sites can differ. -/
def Consistent (m k : Nat) (u : Term) (h : Fin m → Nat) :=
  (∀ i, k+1 ≤ h i) ∧ ∀ {j v} {t : Tree m}, Steps j u v → Site t 0 v → t.Fits k h

theorem rowContext (r : Row n m a vs) (c : Clean (.scope 0) Γ)
    (d : Reduced n Γ (wrap m u) a p)
    (e : ∀ i, i < m → ∃ b, vs[i]? = some b ∧ Deriv n Γ (first k) b) :
    ∃ (h : Fin m → Nat), ∃ Δ b, Given n k 0 h Δ ∧ Clean (.scope 0) Δ ∧ Deriv n Δ u b := by
  obtain ⟨_,_,w⟩ := r.under c d
  have clean : Clean (.scope 0) vs := by
    intro b hb
    obtain ⟨i,j⟩ := List.mem_iff_getElem?.mp hb
    obtain ⟨_,f,y⟩ := e i (by rw [← r.length]; exact (List.getElem?_eq_some_iff.mp j).choose)
    rw [j] at f
    cases f
    exact y.closed c
  let h (i : Fin m) := (vs[i.val]?.getD bottom).rightLen
  have g : Given n k 0 h (vs ++ Γ) := by
    intro i
    obtain ⟨b,p,v⟩ := e i i.isLt
    have lt : i.val < vs.length := r.length.symm ▸ i.isLt
    exact ⟨b,by simp [List.getElem?_append_left lt,p],extend v c clean,by simp [h,p]⟩
  have all := List.forall_mem_append.mpr ⟨clean,c⟩
  exact ⟨h,_,_,g,all,w.forget⟩

theorem readRow (l : n ≤ k+1) (r : Row n m a vs) (c : Clean (.scope 0) Γ)
    (d : Reduced n Γ (wrap m u) a p)
    (e : ∀ i, i < m → ∃ b, vs[i]? = some b ∧ Deriv n Γ (first k) b) :
    ∃ h, Consistent m k u h := by
  obtain ⟨h,_,_,g,all,w⟩ := rowContext r c d e
  exact ⟨h,g.long all,fun s v => after l g all w s v⟩

def block (m k : Nat) (u : Term) := give m (wrap m u) (fun _ => first k)

theorem required (l : n ≤ k+1) (d : Typable n (block m k u)) :
    ∃ h, Consistent m k u h := by
  obtain ⟨_,_,c,w⟩ := d
  obtain ⟨_,q⟩ := normalize w c
  obtain ⟨_,_,_,v,r,e⟩ := extract q
  exact readRow l r (pruneClean c) v e

theorem observed (l : n ≤ k+1) (d : Typable n f) (s : Steps j f v)
    (b : Inside (block m k u) v) : ∃ h, Consistent m k u h :=
  required l ((d.steps s).inside b)

end FrontierResearch.Span
