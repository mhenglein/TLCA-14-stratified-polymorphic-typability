import FrontierResearch.RevealFail

namespace FrontierResearch.Reserve
open Span Span.Tree

def height (h : Fin m → Nat) : Tree m → Nat
  | .slot i => h i
  | .later t => height h t + 1
  | .join f _ => height h f - 1

/-- Guarantee d more unused inputs. At a literal slot call count
only the k supplied by that slot, ignoring any available in its input. -/
inductive Good (k : Nat) (h : Fin m → Nat) : Tree m → Nat → Prop where
  | slot : Good k h (.slot i) 0
  | later : Good k h t d → Good k h (.later t) (d+1)
  | call : Good k h a e → h i = height h a + (k+1) → Good k h (.join (.slot i) a) k
  | skip : Good k h f (d+1) → Good k h a e → Good k h (.join f a) d

theorem counts (p : Good k h t d) :
    t.Fits k h ∧ d ≤ (t.result k).2 ∧ t.lengthAt k h = height h t := by
  induction p with
  | slot => exact ⟨True.intro,Nat.le_refl _,rfl⟩
  | later _ ih =>
    refine ⟨ih.1,Nat.succ_le_succ ih.2.1,?_⟩
    simp only [lengthAt,result,height,← Nat.add_assoc,← ih.2.2]
  | call _ e ih =>
    refine ⟨⟨True.intro,ih.1,fun _ => e.trans (by rw [ih.2.2])⟩,Nat.le_add_right _ _,?_⟩
    rw [height,height,e,← ih.2.2]
    simp only [lengthAt,result]
    omega
  | @skip f d a _ _ _ x y =>
    obtain ⟨u,v,z⟩ := x
    cases eq : (f.result k).2 with
    | zero => omega
    | succ r =>
      refine ⟨⟨u,y.1,fun e => by omega⟩,?_,?_⟩
      · simp only [result,eq]
        omega
      · rw [height,← z]
        simp only [lengthAt,result,eq]
        omega

def pad : Nat → Tree m → Tree m
  | 0,t => t
  | j+1,t => .later (pad j t)

theorem padded (p : Good k h t d) (j) : Good k h (pad j t) (d+j) := by
  induction j with
  | zero => exact p
  | succ j ih => exact .later ih

theorem padHeight (h : Fin m → Nat) (j) (t : Tree m) :
    height h (pad j t) = height h t + j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pad,height,ih,Nat.add_assoc]

end FrontierResearch.Reserve
