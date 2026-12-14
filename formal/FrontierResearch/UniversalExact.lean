import FrontierResearch.UniversalRead

namespace FrontierResearch.Universal
open Term Ty ManyCalls Difference Hide

/-- Each translated entry depends only on the receiver, this entry
and whether the order reaches four. -/
def item (n : Nat) (h v : Term) := if 4 ≤ n then high h v else low h v

theorem build (pos : 2 ≤ n) (ok : Joint n h g v) :
    Joint n receiver g (fun e => item n h (v e)) := by
  by_cases hi : 4 ≤ n
  · simpa only [item,if_pos hi] using buildHigh hi ok
  · simpa only [item,if_neg hi] using buildLow pos ok

theorem reflect (pos : 2 ≤ n) (mem : i ∈ g)
    (ok : Joint n receiver g (fun e => item n h (v e))) : Joint n h g v := by
  by_cases hi : 4 ≤ n
  · simp only [item,if_pos hi] at ok
    exact readHigh mem ok
  · simp only [item,if_neg hi] at ok
    exact readLow (by omega) (by omega) mem ok

theorem exact (pos : 2 ≤ n) (ne : g ≠ []) :
    Joint n receiver g (fun e => item n h (v e)) ↔ Joint n h g v := by
  obtain ⟨i,mem⟩ := List.exists_mem_of_ne_nil g ne
  exact ⟨reflect pos mem,build pos⟩

theorem single : Joint n h [(0,0)] (fun _ => v) ↔ Typable n (.app h v) := by
  constructor
  · rintro ⟨_,_,_,c,f,x⟩
    exact ⟨_,_,c,.app f (x _ List.mem_cons_self)⟩
  · rintro ⟨_,_,c,d⟩
    obtain ⟨_,_,a,b⟩ := appParts d
    exact ⟨_,_,_,c,a,fun _ _ => b⟩

theorem application (pos : 2 ≤ n) :
    Typable n (.app receiver (item n h v)) ↔ Typable n (.app h v) :=
  single.symm.trans ((exact (h := h) (v := fun _ => v) pos (by simp)).trans single)

theorem form : Scoped 0 receiver ∧ Final receiver := by
  have q : Final last := .lam (.lam .var)
  have p := Final.var (i := 0) |>.app (Silent.firstFinal 2) rfl
  exact ⟨by simp [receiver,call,first,delay,last,Scoped],
    ((p.app (Silent.firstFinal 1) rfl).app (p.app q rfl) rfl).lam⟩

theorem preserved (h₀ : Scoped d h) (v₀ : Scoped d v) (hf : Final h) (vf : Final v) :
    Scoped d (item n h v) ∧ Final (item n h v) := by
  have sh : Scoped (d+1) h.shift := h₀.ren (fun _ e => Nat.succ_lt_succ e)
  have sv : Scoped (d+1) v.shift := v₀.ren (fun _ e => Nat.succ_lt_succ e)
  have fh := hf.renamed Nat.succ
  have fv := vf.renamed Nat.succ
  unfold item
  split
  · have cp : Scoped d (pair h v) := ⟨⟨Nat.zero_lt_succ _,sh⟩,sv⟩
    have fp : Final (pair h v) := ((Final.var.app fh rfl).app fv rfl).lam
    exact ⟨cp.ren (fun _ e => Nat.succ_lt_succ e),(fp.renamed Nat.succ).lam⟩
  · have s : Scoped (d+2) h.shift.shift := sh.ren (fun _ e => Nat.succ_lt_succ e)
    have t : Scoped (d+2) v.shift.shift := sv.ren (fun _ e => Nat.succ_lt_succ e)
    have ci : Scoped (d+2) ident := Nat.zero_lt_succ _
    have fi : Final ident := .lam .var
    have r := fh.renamed Nat.succ
    have ca : Scoped (d+2) (active h v) :=
      ⟨⟨⟨Nat.zero_lt_succ _,s⟩,s⟩,⟨⟨show 1 < d+2 by omega,t⟩,ci⟩,ci⟩
    have fa : Final (active h v) :=
      .app ((Final.var.app r rfl).app r rfl)
        (((Final.var.app (fv.renamed Nat.succ) rfl).app fi rfl).app fi rfl) rfl
    exact ⟨ca.ren (fun _ e => Nat.succ_lt_succ e),(fa.renamed Nat.succ).lam.lam.lam⟩

end FrontierResearch.Universal
