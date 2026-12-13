import FrontierResearch.ContactLocalLabel
import FrontierResearch.ContactHeight
import FrontierResearch.ContactAddressCut

namespace FrontierResearch.Contact.Local
open Msg Reply Ty Fixed

/-- A witness is used only to show the counters never remove *every*
successful play. It need not predict the length of the play. -/
def fits (v : Val) (d : Nat) : Msg → Prop
  | post x (call ..) => ht (v x) ≤ d
  | transmit _ x y | replay _ x _ y => ht (v x) ≤ d ∧ ht (v y) ≤ d
  | _ => True

def Within (v : Val) (s : Tagged) := ∀ a ∈ s, fits v a.2 a.1

theorem headFit : Within v (a::s) ↔ fits v a.2 a.1 ∧ Within v s :=
  by simp [Within]

theorem joinFit : Within v (s ++ t) ↔ Within v s ∧ Within v t :=
  by simp only [Within,List.forall_mem_append]

theorem moveFit (e : w ∘ up = v) (a : Within v s) : Within w (moved s) := by
  intro p h
  obtain ⟨⟨m,j⟩,b,rfl⟩ := List.mem_map.mp h
  have l := a _ b
  have eq (x) : w (up x) = v x := congrFun e x
  cases m with
  | post _ u => cases u <;> simp only [fits,move,eq] at * <;> exact l
  | _ => simp only [fits,move,eq] at * <;> exact l

theorem clearFit (n k : Nat) (a : Within v s) : Within (clear n k v) s := by
  rintro ⟨m,j⟩ b
  have l := a _ b
  cases m with
  | post _ u => cases u <;> simp only [fits,htClear] at * <;> exact l
  | _ => simp only [fits,htClear] at * <;> exact l

theorem firstFit (p : Proper n v) (g : Strong n v s) (a : Timing.Plain s) :
    ∃ w, Proper n w ∧ Strong n w s ∧ Within w (tag (marks n s) s) := by
  refine ⟨_,Cut.shrinkProper p,rebuild p g a,?_⟩
  let w := Cut.shrink n (base s) (weights n v s) ∘ v
  have l (x) : ht (w x) ≤ marks n s := Nat.le_trans (shrinkHt (v x)) (weightCount n v s)
  intro u e
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp e
  change fits w _ m
  cases m with
  | post _ r => cases r <;> first | trivial | exact l _
  | probe => trivial
  | _ => exact ⟨l _,l _⟩

theorem guardFit (v : Val) (ks xs : List Nat) :
    Within v ((guard ks d xs).map (child j)) := by
  simp only [Within,guard,List.forall_mem_map,List.forall_mem_flatMap,child,fits,implies_true]

theorem carriersFit (v : Val) (ks : List Nat) :
    Within v ((carriers ks).map (child j)) := by
  simp [Within,carriers,child,fits]

theorem bounds (h : Strong n v (post x (call ks a b)::s)) :
    ht (v x) = max (ht (v a)) (ht (v b)) + 1 :=
  htPair (strongCons.mp h).1.2.2

theorem equalChildren (e : Strong n w (twin is (cell ∘ f) a b 0 1))
    (c : Strong n w (carriers ks)) (r : is.map f = ks) :
    ht (w 0) = ht (w a) ∧ ht (w 1) = ht (w b) := by
  have z : ∀ i, ht (table is (w ∘ cell ∘ f) i) = 0 := by
    intro i
    unfold table; split
    · rename_i m
      have v := strongCarriers.mp c (f i) (by rw [← r]; exact List.mem_map_of_mem m)
      simp [v,ht]
    · rfl
  have l := strongTwin.mp e
  simp only [sub,Ty.arr.injEq] at l
  rw [← l.1,← l.2]
  exact ⟨htSub _ z,htSub _ z⟩

end FrontierResearch.Contact.Local
