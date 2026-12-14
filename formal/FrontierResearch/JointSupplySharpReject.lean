import FrontierResearch.JointSupplySharp

namespace FrontierResearch.JointSupply.Sharp
open MixedLower

theorem routes {s : Fin m → Series} (h : Read n s (route e i d) b) :
    ∃ a, Read n s e a ∧ Link n (a.drop d) b := by
  induction d generalizing b with
  | zero => exact ⟨_,h,by rw [Series.zero]; exact Link.refl ..⟩
  | succ d ih =>
    cases h with
    | join _ w _ l _ =>
      obtain ⟨a,z,u⟩ := ih w
      exact ⟨_,z,by rw [← Series.twice]; exact (u.drop 1).trans l⟩

theorem returns {s : Fin 5 → Series} (v : Read n s (inside d) b) : Link n (s 0) b := by
  cases v with
  | bind _ _ h l =>
    cases h with
    | slot _ e => exact Link.trans (a := s 0) e l

theorem clash {s : Fin 4 → Series} (g : Seed n (seeds d) s)
    (pos : 1 ≤ n) (v : Read n s (mainGraph d) b) (z : (s 1).long 0) : False := by
  cases v with
  | @bind _ _ _ _ x _ _ _ a h _ =>
    have px := pushAll (a.present (Seed.present g)) (Seed.present g)
    cases h with
    | @bind _ _ _ _ y _ _ _ b r _ =>
      have q : Link n x y := returns b
      cases r with
      | @bind _ _ _ _ w _ _ _ t u _ =>
        have hx : x.hit d (d+3) := (firstFacts (pushAll (b.present px) px) pos t (k := d+3) (g 0).2).2.1
        cases u with
        | @join _ _ _ _ f _ _ _ op arg _ call =>
          obtain ⟨p,k,l⟩ := routes op
          cases k with
          | check _ t e lt =>
            obtain ⟨hz,m⟩ := waitLong t (k := d+4) (g 1).2 z
            have xy : Link n x p := q.trans lt
            have cmp : Link n (x.drop d) f := (xy.drop d).trans l
            have h : x.hit (d+(d+4)) (d+4) := e.send _ _ hz
            have needed : x.long (d+(d+4)) := (e.keep _ _ hz).mp m
            have active := call (d+3) (cmp.send 0 _ hx)
            have vhit : f.hit (d+4) (d+3) := by
              cases arg with
              | slot _ q => exact active.2.send 0 _ (q.send _ _ (g 3).2)
            have eq := op.valid.same _ _ _ vhit (cmp.send (d+4) _ h)
              ((cmp.keep (d+4) _ h).mp needed)
            omega

theorem rejects (d : Nat) : ¬ test (d+4) (seeds d) (graphs d) := by
  have l : ∀ i, i < 4 → d+4 ≤ seeds d i + 1 := by
    intro i _
    unfold seeds
    split <;> omega
  rw [← pass_iff (by omega) l]
  rintro ⟨s,g,u⟩
  obtain ⟨⟨_,h⟩,r⟩ := List.forall_mem_cons.mp u
  obtain ⟨_,v⟩ := (List.forall_mem_cons.mp r).1
  apply clash g (by omega) h
  cases v with
  | join _ f _ _ c =>
    cases f with
    | slot _ k => exact (backCall (g _).1 k c _ (g _).2).1

end FrontierResearch.JointSupply.Sharp
