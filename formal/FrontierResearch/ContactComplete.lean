import FrontierResearch.ContactReplay

namespace FrontierResearch.Contact
open Ty Fixed Msg Reply

theorem respond (pos : 1 ≤ n) (p : Proper n v) (h : Strong n v s)
    (e : s.Perm (m :: t)) (c : Challenge u m t) :
    Win n (clear n (base s) v) u m t (early n s) := by
  have h' := clearStrong h (lowerBase s)
  have inv : Strong n (clear n (base s) v) (m :: t) := fun _ k => h' _ (e.mem_iff.mpr k)
  have sep : ∀ b ∈ m :: t, apart (labels b) (early n s) :=
    fun _ k => separate (lowerBase s _ (e.mem_iff.mpr k)) n
  have fresh : ∀ x, Away (early n s) (clear n (base s) v x) := fun _ => riseAway _ _ _
  have q := clearProper p (base s)
  obtain ⟨head,tail⟩ := strongCons.mp inv
  have sz : Size n (early n s) := lotSize _ _
  have dis := sep _ List.mem_cons_self
  cases c with
  | clash a ne =>
    exact clash q tail (tail _ a) head ne sz (sep _ (List.mem_cons_of_mem _ a)) dis fresh
  | send a => exact send pos q tail (tail _ a) head sz dis fresh
  | copy _ => exact copy q tail head sz dis fresh

theorem deadline (pos : 1 ≤ n) (d : Nat) (p : Proper n v) (h : Strong n v s)
    (le : cost v s ≤ d) : Play n d s := by
  induction d generalizing v s with
  | zero =>
    apply resting (h.safe p)
    rintro ⟨m,t,u,e,c⟩
    obtain ⟨_,_,_,_,_,_,_,lt⟩ := respond pos p h e c
    rw [clearCost] at lt
    rw [costPerm e] at le
    omega
  | succ d ih =>
    rw [Play]
    refine ⟨h.safe p,?_⟩
    intro m t u e c
    obtain ⟨r,f,a,w,_,q,g,lt⟩ := respond pos p h e c
    rw [clearCost] at lt
    rw [costPerm e] at le
    exact ⟨r,f,a,ih q g (by omega)⟩

theorem complete (pos : 1 ≤ n) (p : Proper n v) (h : Strong n v s) : Runs n s :=
  ⟨cost v s,deadline pos _ p h (Nat.le_refl _)⟩

end FrontierResearch.Contact
