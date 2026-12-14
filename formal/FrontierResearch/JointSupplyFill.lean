import FrontierResearch.JointSupplyRules

namespace FrontierResearch.JointSupply
open MixedLower MixedClose

theorem fill {s : Fin m → Series} {ids : Fin m → Nat}
    (pos : 1 ≤ n) (h : ∀ i, Present (s i)) (v : Read n s t u)
    {a : Table} (l : ∀ i, Good n (a i))
    (g : ∀ i, ids i < b) (w : ∀ i, a (ids i) = s i) :
    ∃ c : Table, Before b a c ∧ (∀ i, Good n (c i)) ∧ c b = u ∧ Fits n c (rules ids b t) := by
  induction v generalizing a b with
  | blank h0 pr =>
    obtain ⟨c,f,p,z⟩ := put l ⟨h0,Nat.le_trans pos (tallOf h0 pr)⟩ b
    exact ⟨c,f,p,z,by simp [Fits,rules]⟩
  | @slot _ u i _ h0 e =>
    obtain ⟨c,f,p,z⟩ := put l ⟨h0,Nat.le_trans pos (tallOf h0
      ((Read.slot h0 e).present h))⟩ b
    refine ⟨c,f,p,z,(slotRule _).mpr ?_⟩
    rwa [z,f _ (g i),w]
  | @later _ u _ t x h0 t0 e ih =>
    have y := (Read.later h0 t0 e).tall h
    obtain ⟨c,f,p,z⟩ := put l ⟨h0,Nat.le_trans pos y⟩ b
    obtain ⟨d,j,q,w0,r⟩ := ih (ids := ids) h p (b := b+1)
      (fun i => Nat.lt_succ_of_lt (g i)) (fun i => (f _ (g i)).trans (w i))
    have eq := (j b (by omega)).trans z
    refine ⟨d,fun i o => (j _ (by omega)).trans (f i o),q,eq,(laterRule _).mpr ⟨?_,r⟩⟩
    rwa [eq,w0]
  | @join _ u _ t x t' y h0 l1 l2 e step left right =>
    have tall := (Read.join h0 l1 l2 e step).tall h
    obtain ⟨c,f,p,z⟩ := put l ⟨h0,Nat.le_trans pos tall⟩ b
    have m := fun i => Nat.lt_succ_of_lt (g i)
    obtain ⟨d,j,q,i,r⟩ := left h p m (fun i => (f _ (g i)).trans (w i))
    have := positive t
    obtain ⟨a',j',q',i',r'⟩ := right (ids := ids) h q (b := b+1+size t)
      (fun i => by have := g i; omega)
      (fun i => (j _ (m i)).trans ((f _ (g i)).trans (w i)))
    have eq := (j' b (by omega)).trans ((j b (by omega)).trans z)
    have e' := (j' (b+1) (by omega)).trans i
    refine ⟨a',fun i o => (j' _ (by omega)).trans ((j _ (by omega)).trans (f _ o)),q',eq,
      (joinRule _ _).mpr ⟨?_,?_,r.keep (ranges t m (Nat.le_refl _)) j',r'⟩⟩
    · rwa [eq,e']
    · rwa [i',e']
  | @bind _ u s t x t' y h0 l1 l2 e left right =>
    have tall := (Read.bind h0 l1 l2 e).tall h
    obtain ⟨c,f,p,z⟩ := put l ⟨h0,Nat.le_trans pos tall⟩ b
    have m := fun i => Nat.lt_succ_of_lt (g i)
    obtain ⟨d,j,q,i,r⟩ := left h p m (fun i => (f _ (g i)).trans (w i))
    have := positive t
    have scope : ∀ k, push (b+1) ids k < b+1+size t :=
      pushAll (P := fun j => j < b+1+size t) (by omega) (fun i => by have := g i; omega)
    have val : ∀ k, d (push (b+1) ids k) = push x s k := by
      intro k
      cases k using Fin.cases with
      | zero => exact i
      | succ k => simpa using (j _ (m k)).trans ((f _ (g k)).trans (w k))
    obtain ⟨a',j',q',i',r'⟩ := right (pushAll (l1.present h) h) q scope val
    have eq := (j' b (by omega)).trans ((j b (by omega)).trans z)
    refine ⟨a',fun i o => (j' _ (by omega)).trans ((j _ (by omega)).trans (f _ o)),q',eq,
      (bindRule _ _).mpr ⟨?_,r.keep (ranges t m (Nat.le_refl _)) j',r'⟩⟩
    rwa [eq,i']

  | @check _ u _ _ i j _ h0 arg t e ih =>
    have tall := (Read.check h0 arg t e).tall h
    obtain ⟨c,f,p,z⟩ := put l ⟨h0,Nat.le_trans pos tall⟩ b
    have m := fun i => Nat.lt_succ_of_lt (g i)
    obtain ⟨d,k,q,w0,r⟩ := ih h p m (fun i => (f _ (g i)).trans (w i))
    have eq := (k b (by omega)).trans z
    refine ⟨d,fun i o => (k _ (by omega)).trans (f i o),q,eq,(checkRule _ _ _).mpr ⟨?_,?_,r⟩⟩
    · rwa [w0,k _ (m i),f _ (g i),w]
    · rwa [eq,k _ (m j),f _ (g j),w]

theorem recover {a : Table} {ids : Fin m → Nat} (t : Expr m) (l : ∀ i, Good n (a i))
    (pr : ∀ i, Present (a i)) (v : Fits n a (rules ids b t)) : Read n (fun i => a (ids i)) t (a b) := by
  induction t generalizing b with
  | blank => exact .blank (l _).1 (pr _)
  | slot i => exact .slot (l _).1 ((slotRule i).mp v)
  | later t ih =>
    obtain ⟨p,q⟩ := (laterRule t).mp v
    exact .later (l _).1 (ih q) p
  | join f t x y =>
    obtain ⟨p,q,u,w⟩ := (joinRule f t).mp v
    exact .join (l _).1 (x u) (y w) p q
  | bind x t l0 r0 =>
    obtain ⟨p,u,w⟩ := (bindRule x t).mp v
    have h : (fun i => a (push (b+1) ids i)) = push (a (b+1)) (fun i => a (ids i)) := by
      funext i
      cases i using Fin.cases <;> simp
    have y := r0 w
    rw [h] at y
    exact .bind (l _).1 (l0 u) y p

  | check i j t ih =>
    obtain ⟨p,q,u⟩ := (checkRule i j t).mp v
    exact .check (l _).1 (ih u) p q

end FrontierResearch.JointSupply
