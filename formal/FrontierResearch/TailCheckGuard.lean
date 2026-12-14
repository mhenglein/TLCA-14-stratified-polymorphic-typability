import FrontierResearch.TailCloseExact

namespace FrontierResearch.TailClose
open Span TailDemand

/-- The third operator has one unused parameter. -/
def ignored : List (Tree 3) :=
  [.join (.slot 0) (.slot 1),.join (.slot 0) (.slot 2),.join (.later (.slot 1)) (.slot 2)]

theorem ignoredPass : Typable 2 (program 1 ignored) := by
  have h : ∀ t ∈ ignored, SpineBound.short 2 t 0 := by
    simp [ignored,SpineBound.short]
  have q : Pass 1 ignored := by
    refine ⟨fun i => if i.val = 0 then 4 else 2,fun i => ?_,?_⟩
    · dsimp only
      split <;> decide
    · simp [ignored,Tree.Fits,Tree.lengthAt,Tree.result]
  exact (SpineBound.exact (by decide) h).mpr (.inr q.quiet)

def specimen := forest 1 3 ignored

theorem step (i j : Nat) (p : ⟨i,j,0,.plain⟩ ∈ specimen) (l : i < 3) :
    Reach 2 3 B specimen j 0 :=
  .up (r := ⟨i,j,0,.plain⟩) p (by simp) (.inl (by simp)) (Nat.zero_le _) (.seed l)

theorem guard :
    test 2 1 ignored ∧ ¬ Reach 2 3 (limit 1 13) specimen 10 0 := by
  have ok := (TailClose.exact (by decide)).mp ignoredPass
  refine ⟨ok,fun t => ?_⟩
  have q : Span.Quiet (active 2 3 (limit 1 13) 13 specimen) := ok.resolve_left (by decide)
  obtain ⟨h,_,v⟩ := heights (k := 1) (contained ignored (Nat.le_refl _) (Nat.le_refl _)) q
  have x := step 0 4 (B := limit 1 13) (by simp [specimen,forest,ignored,rules,size]) (by decide)
  have y := step 0 7 (B := limit 1 13) (by simp [specimen,forest,ignored,rules,size]) (by decide)
  change Potential 2 3 (limit 1 13) specimen h at v
  simp [Potential,specimen,forest,ignored,rules,size] at v
  obtain ⟨_,rx,a,b,_,ry,c,d,_,late,e,f,g⟩ := v
  have := rx x
  have := ry y
  have := late t
  omega

end FrontierResearch.TailClose
