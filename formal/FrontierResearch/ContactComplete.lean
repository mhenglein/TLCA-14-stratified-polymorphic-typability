import FrontierResearch.ContactReplay

namespace FrontierResearch.Contact
open Ty Fixed Msg Reply

theorem respond (pos : 1 ≤ n) (p : Proper n v) (h : Strong n v s)
    (e : s.Perm (m :: t)) (c : Challenge u m t) : New n (Win n v u m t) := by
  have inv : Strong n v (m :: t) := fun _ k => h _ (e.mem_iff.mpr k)
  obtain ⟨head,tail⟩ := strongCons.mp inv
  cases c with
  | clash q ne => exact clash p tail (tail _ q) head ne
  | send q => exact send pos p tail (tail _ q) head
  | copy a => exact copy p tail a head

theorem deadline (pos : 1 ≤ n) (d : Nat) (p : Proper n v) (h : Strong n v s)
    (le : cost v s ≤ d) : Play n d s := by
  induction d generalizing v s with
  | zero =>
    apply resting (h.safe p)
    rintro ⟨m,t,u,e,c⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,lt⟩ := (respond pos p h e c).take
    rw [costPerm e] at le
    omega
  | succ d ih =>
    rw [Play]
    refine ⟨h.safe p,?_⟩
    intro m t u e c
    obtain ⟨b,f⟩ := respond pos p h e c
    refine ⟨b,fun ks sz freshKeys => ?_⟩
    obtain ⟨r,f,a,w,_,q,g,lt⟩ := f _ sz freshKeys
    rw [costPerm e] at le
    exact ⟨r,f,a,ih q g (by omega)⟩

theorem complete (pos : 1 ≤ n) (p : Proper n v) (h : Strong n v s) : Runs n s :=
  ⟨cost v s,deadline pos _ p h (Nat.le_refl _)⟩

end FrontierResearch.Contact
