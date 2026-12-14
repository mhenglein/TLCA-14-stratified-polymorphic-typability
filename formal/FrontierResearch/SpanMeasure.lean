import FrontierResearch.SpanDepth

namespace FrontierResearch.Span
open Term Ty

/-- Every derived occurrence has the length read by the operation.
No assumption on argument positions or on the number of skips. -/
def Measured (k : Nat) (h : Fin m → Nat) (t : Tree m) (b : Ty) :=
  t.Fits k h ∧ t.lengthAt k h = b.rightLen

theorem tall {h : Fin m → Nat} {t : Tree m} (g : Given n k o h Γ)
    (c : Clean (.scope 0) Γ) (v : Measured k h t b) : k+1 ≤ b.rightLen := by
  rw [← v.2]
  exact Nat.le_trans (g.long c _) (Nat.le_add_right _ _)

theorem take {h : Fin m → Nat} {f a : Tree m} (l : n ≤ k+1) (g : Given n k o h Γ)
    (c : Clean (.scope 0) Γ) (u : Deriv n Γ (f.term o) (.arr x b))
    (p : Measured k h f (.arr x b)) (q : Measured k h a x) :
    Measured k h (.join f a) b := by
  have count (e : (f.result k).2 = 0) : b.rightLen = x.rightLen + k := by
    have r := f.evaluate k
    rw [e,Shell.hold] at r
    exact exposedFirst r c (g.fill c u) (Nat.le_trans l (tall g c q))
  have v := p.2
  rw [rightLen] at v
  refine ⟨⟨p.1,q.1,fun e => ?_⟩,?_⟩
  · rw [v,q.2,count e,Nat.add_assoc]
  · cases e : (f.result k).2 with
    | zero =>
      have w := q.2
      rw [Tree.lengthAt] at w
      simp only [Tree.lengthAt,Tree.result,e,count e]
      omega
    | succ j =>
      rw [Tree.lengthAt,e] at v
      simp only [Tree.lengthAt,Tree.result,e]
      omega

theorem measure {h : Fin m → Nat} {t : Tree m} (l : n ≤ k+1) (g : Given n k o h Γ)
    (c : Clean (.scope 0) Γ) (d : Deriv n Γ (t.term o) b) : Measured k h t b := by
  generalize e : t.term o = y at d
  induction d generalizing t o with
  | var v =>
    cases t with
    | slot i =>
      cases e
      obtain ⟨_,w,_,p⟩ := g i
      rw [w] at v
      cases v
      exact ⟨True.intro,p.symm⟩
    | _ => cases e
  | lam cl _ ih =>
    cases t with
    | later t =>
      cases e
      obtain ⟨p,r⟩ := ih (t := t) (g.under c _) (List.forall_mem_cons.mpr ⟨cl,c⟩) rfl
      exact ⟨p,congrArg Nat.succ r⟩
    | _ => cases e
  | app w _ x y =>
    cases t with
    | join f a =>
      cases e
      exact take l g c w (x g c rfl) (y g c rfl)
    | _ => cases e
  | gen _ _ ih =>
    obtain ⟨p,q⟩ := ih g c e
    exact ⟨p,by rw [rightLen,lenClose,q]⟩
  | @inst _ _ b u _ cost _ ih =>
    have v := ih g c e
    have r : k+1 ≤ b.rightLen := tall g c v
    exact ⟨v.1,by rw [deepEnd b (by omega)]; exact v.2⟩

end FrontierResearch.Span
