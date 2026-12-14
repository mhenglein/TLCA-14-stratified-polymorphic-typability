import FrontierResearch.JointSupplyDirect

namespace FrontierResearch.JointSupply
open Term Span

/-- Entry-by-entry inclusion of the different-arity projection lists. -/
def embed : Tree m → Expr m
  | .slot i => .slot i
  | .later t => .later (embed t)
  | .join f t => .join (embed f) (embed t)

theorem embedOne (p) (t : Tree m) : Compile p (plain m) (t.term 0) (embed t) := by
  induction t with
  | slot => exact .slot rfl
  | later t ih =>
    rw [Tree.delayTerm]
    exact .later ih
  | join _ _ l r => exact .join l r

theorem embedAll (p) (ts : List (Tree m)) :
    Compiled p m (ts.map (Tree.term 0)) (ts.map embed) := by
  induction ts with
  | nil => exact .nil
  | cons t _ ih => exact .cons (embedOne p t) ih

theorem source (r : Nat → Nat) (ts : List (Tree m)) :
    original m r (ts.map (Tree.term 0)) = MixedPair.listTerm r ts := by
  unfold original MixedPair.listTerm
  congr 2
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons,List.foldr_cons,collect,ih]
    exact congrArg _ (Tree.move t 0 1 Nat.succ (fun _ => rfl))

theorem conserves {r : Nat → Nat} {ts : List (Tree m)}
    (pos : 2 ≤ n) (l : ∀ i, i < m → n ≤ r i+1) :
    test n r (ts.map embed) ↔ MixedClose.test n r ts := by
  rw [← direct (embedAll (n-2) ts) pos l,source,MixedClose.exact pos l]

/-- The same comparisons suffice without the final collector. -/
theorem entry {r : Nat → Nat} (h : Compile (n-2) (plain m) t e)
    (pos : 2 ≤ n) (l : ∀ i, i < m → n ≤ r i+1) :
    Typable n (Overlap.block m (fun i => first (r i)) t) ↔ test n r [e] := by
  rw [← pass_iff (by omega) l]
  obtain ⟨p,rfl⟩ : ∃ p, n=p+2 := ⟨n-2,by omega⟩
  change Compile p (plain m) t e at h
  constructor
  · intro w
    obtain ⟨Γ,a,_,_,x,d⟩ := Overlap.unpack w
    have g := seeds l x
    have z : Env (p+2) (From (p+2)) (plain m) (Word.env m a Γ)
        (fun i => MixedLower.witness (p+2) (a i.val)) :=
      ⟨fun i => (g i).1,g.present,fun i => ⟨_,Word.lookup i.isLt,rfl⟩⟩
    exact ⟨_,g,by simpa only [List.mem_singleton,forall_eq] using
      (show ∃ b, Read (p+2) _ e b from ⟨_,(h.lower z x.allClean x.allTrim d).1⟩)⟩
  · rintro ⟨a,g,r⟩
    obtain ⟨_,d⟩ := r e (by simp)
    apply assemble (a := a) g
    intro Γ c v
    exact ⟨_,h.upper ⟨fun i => (g i).1,Seed.present g,fun i => ⟨_,v i,rfl⟩⟩ c d⟩

end FrontierResearch.JointSupply
