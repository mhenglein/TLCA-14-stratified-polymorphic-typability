import FrontierResearch.CopiesGraph

namespace FrontierResearch.Copies
open Ty Term Overlay

open Binding

theorem renSize (t : Term) (ρ : Nat → Nat) : size (t.ren ρ) = size t := by
  induction t generalizing ρ <;> simp_all [ren,size]

theorem firstSize (k : Nat) : size (first k) = k+2 := by
  have e (r i : Nat) : size (delay i r) = r+1 := by
    induction r generalizing i <;> simp_all [delay,size]
  simp [first,size,e]

theorem trailSize (k : Nat) (t : Term) : size (Switch.trail k t) = size t + 3*k := by
  induction k generalizing t with
  | zero => simp [Switch.trail]
  | succ k ih => rw [Switch.trail,ih,size]; simp [size,ident]; omega

theorem gateSize (k : Nat) (u v : Term) :
    size (gate k u v) = size u + size v + 10 + 4*k := by
  simp only [gate,Relay.send,guardTerm,Term.discard,shift,size,firstSize,trailSize,renSize]
  omega

theorem wrapSize (m : Nat) (t : Term) : size (wrap m t) = size t + m := by
  induction m <;> simp_all [wrap,size,Nat.add_assoc]

theorem supplySize (m k : Nat) (t : Term) :
    size (Word.give m t (fun _ => first k)) = size t + (k+3)*m := by
  induction m generalizing t with
  | zero => simp [Word.give]
  | succ m ih => rw [Word.give,ih,size,firstSize,Nat.mul_succ]; omega

def weight (ts : List Term) := (ts.map (fun t => size t + 1)).sum

theorem rowSize (ts : List Term) : size (row ts) = weight ts + 2 := by
  have z : size (ts.foldr (fun t f => .app f t.shift) (.var 0)) = weight ts + 1 := by
    induction ts with
    | nil => simp [weight,size]
    | cons t ts ih =>
      rw [List.foldr_cons,size,ih]
      simp only [weight,List.map_cons,List.sum_cons,shift,renSize]
      omega
  rw [row,size,z]

theorem weightJoin (ts us) : weight (ts ++ us) = weight ts + weight us := by
  simp [weight]

theorem eachCost (F : α → List Term) (xs : List α) (r : Nat)
    (h : ∀ x, weight (F x) = r) : weight (xs.flatMap F) = r*xs.length := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    rw [List.flatMap_cons,weightJoin,h,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem checkWeight (k o i : Nat) : weight (checks k o i) = 62 + 14*k := by
  simp [checks,weight,outer,testFn,guardTerm,Term.discard,shift,probe,read,gateSize,
    trailSize,renSize,size,ident]
  omega

theorem vertexWeight (k : Nat) (i : Fin m) :
    weight ((vertex i).map (emit k)) = 168 + 35*k := by
  simp [vertex,weight,emit,pairCheck,eitherCheck,forkCheck,outer,inner,testFn,
    read,guardTerm,Term.discard,shift,gateSize,trailSize,renSize,size,ident]
  omega

theorem edgeWeight (k : Nat) (e : Fin m × Fin m) :
    weight ((edge e).map (emit k)) = 93 + 12*k := by
  simp [edge,weight,emit,pairCheck,outer,testFn,guardTerm,Term.discard,shift,gateSize,
    renSize,size,ident]
  omega

/-- Exact constructor count, with one node per variable, lambda and application. -/
theorem graphSize (n : Nat) (es : List (Fin m × Fin m)) :
    size (graphTerm n es) =
    3 + (432+95*(n-1))*m + (93+12*(n-1))*es.length := by
  unfold graphTerm program Overlap.block entries compile
  rw [size,supplySize,wrapSize,rowSize,weightJoin,List.map_append,weightJoin,
    List.map_flatMap,List.map_flatMap,eachCost (fun i : Fin (4*m) => checks (n-1) (4*m) i.val)
      (List.finRange (4*m)) (62 + 14*(n-1)) (fun i => checkWeight _ _ i.val),
    eachCost (fun i : Fin m => (vertex i).map (emit (n-1))) (List.finRange m)
      (168 + 35*(n-1)) (vertexWeight (n-1)),
    eachCost (fun e : Fin m × Fin m => (edge e).map (emit (n-1))) es
      (93 + 12*(n-1)) (edgeWeight (n-1)),
    List.length_finRange,List.length_finRange]
  simp only [Nat.add_mul,← Nat.mul_assoc,Nat.mul_comm (n-1) 4,
    Nat.mul_right_comm 14 (n-1) 4]
  simp only [Nat.mul_assoc]
  omega

end FrontierResearch.Copies
