import FrontierResearch.SkipContrast

namespace FrontierResearch.Skip
open Span Span.Tree

theorem empty (pos : 2 ≤ n) (k : Nat) :
    Typable n (program (m := 0) k []) := by
  apply upper pos
  exact .inr ⟨Fin.elim0,fun i => Fin.elim0 i,by simp⟩

/-- Pretend that every first call costs one, dropping all delays. -/
def UnitFit (k : Nat) (ts : List (Tree m)) :=
  ∃ h : Fin m → Nat, ∀ i j d, graph k ts i j d → h i = h j + 1

def conflict : List (Tree 2) :=
  [.join (.slot 0) (.slot 1), .join (.slot 0) (.later (.slot 1))]

theorem tooWeak (l : n ≤ k+1) :
    UnitFit k conflict ∧ ¬ Typable n (program k conflict) := by
  constructor
  · refine ⟨fun i => if i = 0 then 1 else 0,?_⟩
    rintro i j d ⟨t,e,q⟩
    simp [conflict] at e
    rcases e with rfl | rfl
    · cases q with
      | call => simp [result]
      | fn z | arg z => cases z
    · cases q with
      | call => simp [result]
      | fn z => cases z
      | arg z => cases z with | later w => cases w
  · intro p
    obtain ⟨h,_,v⟩ := lower l p
    have a := (v _ List.mem_cons_self).2.2 rfl
    have b := (v _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.2 rfl
    simp [lengthAt,result] at a b
    omega

def shortcut : List (Tree 3) :=
  [.join (.slot 0) (.slot 1),.join (.slot 1) (.slot 2),
    .join (.slot 0) (.later (.later (.slot 2)))]

theorem tooStrong (pos : 2 ≤ n) :
    ¬ UnitFit 1 shortcut ∧ Typable n (program 1 shortcut) := by
  constructor
  · rintro ⟨h,p⟩
    have a : h 0 = h 1 + 1 :=
      p _ _ _ ⟨_,List.mem_cons_self,.call rfl⟩
    have b : h 1 = h 2 + 1 :=
      p _ _ _ ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,.call rfl⟩
    have c : h 0 = h 2 + 1 :=
      p _ _ _ ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),.call rfl⟩
    omega
  · apply upper pos
    refine .inr ⟨fun i => 6 - 2*i.val,fun i => by change 2 ≤ 6 - 2*i.val; omega,?_⟩
    simp [shortcut,Enough,lengthAt,result]

end FrontierResearch.Skip
