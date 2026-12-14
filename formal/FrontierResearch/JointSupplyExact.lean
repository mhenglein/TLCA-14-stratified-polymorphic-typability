import FrontierResearch.JointSupplyFill
import FrontierResearch.ContactLocalExact

namespace FrontierResearch.JointSupply
open MixedLower MixedClose

theorem fillAll {s : Fin m → Series} {ts : List (Expr m)}
    (pos : 1 ≤ n) (h : ∀ i, Present (s i)) (r : ∀ t ∈ ts, ∃ u, Read n s t u)
    {a : Table} (l : ∀ i, Good n (a i))
    (g : m ≤ b) (w : ∀ i : Fin m, a i.val = s i) :
    ∃ c : Table, Before b a c ∧ (∀ i, Good n (c i)) ∧ Fits n c (forest b ts) := by
  induction ts generalizing b a with
  | nil => exact ⟨a,fun _ _ => rfl,l,by simp [Fits,forest]⟩
  | cons t ts ih =>
    obtain ⟨x,p⟩ := List.forall_mem_cons.mp r
    obtain ⟨_,v⟩ := x
    have lim : ∀ i : Fin m, i.val < b := fun i => by omega
    obtain ⟨c,f,x,_,y⟩ := fill pos h v l lim w
    obtain ⟨d,f',x',y'⟩ := ih p x (show m ≤ b+size t by omega)
      (fun i => (f _ (lim i)).trans (w i))
    rw [forest]
    exact ⟨d,fun i o => (f' _ (by omega)).trans (f _ o),x',
      Fits.append.mpr ⟨y.keep (ranges t lim (Nat.le_refl _)) f',y'⟩⟩

theorem recoverAll {a : Table} (ts : List (Expr m)) (l : ∀ i, Good n (a i))
    (v : Fits n a (forest b ts)) : ∀ t ∈ ts, ∃ u, Read n (MixedClose.slots m a) t u := by
  induction ts generalizing b with
  | nil => simp
  | cons t ts ih =>
    rw [forest,Fits.append] at v
    exact List.forall_mem_cons.mpr ⟨⟨_,recover t l v.1⟩,ih v.2⟩

theorem matching {ts : List (Expr m)} (pos : 1 ≤ n) :
    Possible n r ts ↔ Match n m r (forest m ts) := by
  constructor
  · rintro ⟨s,h,w⟩
    let a (i : Nat) : Series := if l : i < m then s ⟨i,l⟩ else ⟨1,fun _ _ => False,fun _ => False⟩
    have z (i : Fin m) : a i.val = s i := by simp [a,i.isLt]
    have g (i) : Good n (a i) := by
      unfold a
      split
      next l =>
        have := ((h ⟨i,l⟩).1.room _ _ (h _).2).2
        exact ⟨(h _).1,by omega⟩
      · exact ⟨⟨fun _ _ f => f.elim,fun _ _ _ f => f.elim⟩,Nat.zero_lt_one⟩
    obtain ⟨c,f,p,q⟩ := fillAll pos (Seed.present h) w g (Nat.le_refl m) z
    exact ⟨c,p,fun i l => by rw [f _ l,z ⟨i,l⟩]; exact (h _).2,q⟩
  · rintro ⟨a,l,x,y⟩
    exact ⟨MixedClose.slots m a,fun i => ⟨(l _).1,x _ i.isLt⟩,recoverAll ts l y⟩

theorem pass_iff {ts : List (Expr m)} {r : Nat → Nat}
    (pos : 1 ≤ n) (l : ∀ i, i < m → n ≤ r i+1) :
    Possible n r ts ↔ test n r ts := by
  have u := contained ts (Nat.le_refl m) (Nat.le_refl _)
  rw [matching pos]
  exact ⟨MixedClose.sound (x := data n r ts) u,MixedClose.complete (x := data n r ts) u
    (Nat.le_add_right _ _) l rfl⟩

/-- Exact on the full list grammar with arbitrary nested local suppliers. -/
theorem exact {ts : List (Expr m)} {r : Nat → Nat}
    (pos : 2 ≤ n) (l : ∀ i, i < m → n ≤ r i+1) :
    Typable n (program r ts) ↔ test n r ts :=
  (possible_iff pos l).trans (pass_iff (by omega) l)

/-- The full decision procedure and the direct closure always agree. -/
theorem machine {ts : List (Expr m)} {r : Nat → Nat}
    (pos : 2 ≤ n) (l : ∀ i, i < m → n ≤ r i+1) :
    Contact.Local.decideTerm n (program r ts) = true ↔ test n r ts :=
  (Contact.Local.exactDecision (by omega) _).trans (exact pos l)

end FrontierResearch.JointSupply
