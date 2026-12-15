import FrontierResearch.CrossingPair
import FrontierResearch.CrossingSwitch

namespace FrontierResearch.Crossing
open Term Ty Only Relay Switch Overlay Hide Buried

/-- A single live use. No erasure check is inserted in this example. -/
theorem live (s : Nat) : uses 0 (twice s (.var 0)) ≠ 0 := by
  simp [twice,uses]

theorem deep (pos : 2 ≤ n) (le : n ≤ j+1) (lo : n ≤ s+1) :
    Typable n (twice s (first s)) ∧
    (Typable n (.app (.lam (twice s (send k (first s)))) (first k)) ↔ k+2 ≤ n) := by
  have ok : Typable n (twice s (first s)) := ⟨[],_,by simp [Clean],accepts pos s⟩
  refine ⟨ok,?_⟩
  have cl : Scoped 0 (restoreId s) :=
    closedTrail s (d := 2) (u := .app (.var 1) (.var 0)) ⟨Nat.lt_succ_self 1,Nat.zero_lt_succ _⟩
  have src : network k j (.tip ()) (fun _ => twice s (.var 0)) (fun _ => first s) =
      .app (.lam (twice s (send k (first s)))) (first k) := by
    simp only [network,Family.fold,branch,ensure,live,if_false,copies]
    rw [twice,subst,subst,cl.keepSub (by simp)]
    rfl
  rw [← src]
  by_cases x : n ≤ k+1
  · constructor
    · intro d
      exact (reject lo (((commonScope pos le x).same .hole).mp d)).elim
    · omega
  · have y : k+2 ≤ n := by omega
    refine iff_of_true (((localScope pos le y).same .hole).mpr ?_) y
    change Typable n (localResult (twice s (.var 0)) (first s))
    rw [localResult,ensure,if_neg (live s),twice,subst,subst,cl.keepSub (by simp)]
    exact ok

theorem omitted (pos : 2 ≤ n) (le : n ≤ j+1) (k : Nat) :
    ¬ Typable n (network k j (.tip ()) (fun _ => ident) (fun _ => .app dup dup)) := by
  intro z
  by_cases lo : n ≤ k+1
  · exact noLoop n (((commonScope pos le lo).same .hole).mp z).argument
  · have hi : k+2 ≤ n := by omega
    have h := ((localScope pos le hi).same .hole).mp z
    exact noLoop n (Typable.argument (t := ident.discard) h)

def two : Family Bool := .join (.tip true) (.tip false)
def choices (i : Bool) := if i then dup else ident

theorem edgeMatters (pos : 2 ≤ n) (le : n ≤ j+1) (x : k+2 ≤ n) (y : l+2 ≤ n) :
    covers two choices two (fun i => choices (!i)) ∧
    Typable n (both k l j two choices (fun i => choices (!i))) ∧
    ¬ Typable n (both k l j two choices choices) := by
  have c : Ready n [] := ⟨by simp [Clean],by simp [TrimEnv]⟩
  refine ⟨fun w => by simp [endpoints,two,or_comm],?_,?_⟩
  · apply ((pairFree pos le x y).same .hole).mpr
    have d := TransferBound.db pos
    have cl := d.closed c.clean
    have u := Deriv.app d (identityType n)
    have p := Deriv.inst (b := .arr (.ref 0) (.ref 0)) (u := polyId) u pos cl.1
    exact ⟨[],_,c.clean,share pos j c.clean p (.app (.lam cl (.var rfl)) d)⟩
  · intro z
    obtain ⟨Γ,a,c',d⟩ := ((pairFree pos le x y).same .hole).mp z
    obtain ⟨_,v⟩ := normalize d c'
    exact noLoop n ⟨_,_,pruneClean c',((gateIff pos le (ready n c') (pruned _)).mp v.forget).1⟩

end FrontierResearch.Crossing
