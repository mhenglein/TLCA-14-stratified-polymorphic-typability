import FrontierResearch.CopiesThree
import FrontierResearch.CopiesSize

namespace FrontierResearch.Copies
open Ty Term Overlay

open Binding

theorem dummySize (k o : Nat) : size (dummy k o) = k+1 := by
  rw [dummy,wrapSize,size,Nat.add_comm]

theorem chainSize (k d : Nat) (cs : List (Fin m)) :
    size (chain k d cs) = 13 + 4*k + (17+5*k)*cs.length := by
  induction cs generalizing d with
  | nil => rw [chain,gateSize]; simp [size]
  | cons i is ih =>
    rw [chain,size,gateSize,dummySize,List.length_cons,Nat.mul_succ]
    simp only [guardTerm,Term.discard,shift,size,renSize,ih]
    omega

theorem groupSize (k : Nat) (c : List (Fin m)) :
    size (groupTest k c) = (17+5*k)*(c.length+1) := by
  rw [groupTest,size,size,dummySize,chainSize,Nat.mul_succ]
  omega

theorem supplyIdent (m : Nat) (t : Term) :
    size (Word.give m t (fun _ => ident)) = size t + 3*m := by
  induction m generalizing t with
  | zero => simp [Word.give]
  | succ m ih => rw [Word.give,ih,size]; simp [ident,size]; omega

theorem hitSize (k : Nat) (cs : List (List (Fin m))) (es : List (Fin m × Fin m)) :
    size (hitTerm k cs es) = 3 + 4*m + weight (cs.map (groupTest k)) + 6*es.length := by
  have len : weight (es.map conflictTest) = 6*es.length := by
    induction es with
    | nil => simp [weight]
    | cons e es ih =>
      rw [List.map_cons,List.length_cons,Nat.mul_succ]
      simp only [weight,List.map_cons,List.sum_cons,conflictTest,size] at *
      omega
  rw [hitTerm,size,Overlap.block,supplyIdent,wrapSize,rowSize,requests,weightJoin,len]
  omega

theorem paletteCost (k : Nat) (vs : List (Fin m)) :
    weight ((vs.map palette).map (groupTest k)) = (69+20*k)*vs.length := by
  induction vs with
  | nil => simp [weight]
  | cons v vs ih =>
    rw [List.map_cons,List.map_cons,List.length_cons,Nat.mul_succ]
    simp only [weight,List.map_cons,List.sum_cons,groupSize,palette,List.length_map,
      List.length_finRange] at *
    omega

theorem clashesCount (es : List (Fin m × Fin m)) :
    (es.flatMap clashes).length = 3*es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    simp [clashes]; omega

/-- Exact constructor size for all explicitly listed vertices and edges. -/
theorem threeSize (n : Nat) (pos : 2 ≤ n) (es : List (Fin m × Fin m)) :
    size (threeTerm n es) = 3 + (61+20*n)*m + 18*es.length := by
  rw [threeTerm,hitSize,paletteCost,List.length_finRange,clashesCount]
  rw [show 61+20*n = 12+(69+20*(n-1)) by omega,Nat.add_mul 12]
  omega

end FrontierResearch.Copies
