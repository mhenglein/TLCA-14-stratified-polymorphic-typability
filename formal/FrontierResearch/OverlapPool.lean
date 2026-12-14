import FrontierResearch.OverlapCalls

namespace FrontierResearch.Overlap
open Term Ty Word Difference Shell Opaque

/-- Operations use only the original suppliers and previously seen
untyped terms. The three premises of transfer may come from different
observations, and all may be used again. -/
inductive Pool (n m : Nat) (u : Nat → Term) (b : Term) : Term → Prop where
  | start : Pool n m u b b
  | see : Pool n m u b t → Find w t → Pool n m u b w
  | reduce : Pool n m u b t → Relay.Run t w → Pool n m u b w
  | supply : Pool n m u b t → i < m → SomeUses i (lift m (u i)) t w → Pool n m u b w
  | copy : Pool n m u b (.app (.var r) v) → Pool n m u b t →
      r < m → Long n (u r) → Copy r v t w → Pool n m u b w
  | transfer : Pool n m u b (.app (.var r) (.var i)) →
      Pool n m u b (.app (.var r) (hold d v)) → Pool n m u b t →
      r < m → Long n (u r) → i < m → LongEnough d (u i) → n ≤ d+1 →
      SomeUses i (hold d v) t w → Pool n m u b w

theorem common (s : Pool n m u b t) (x : Inputs n m u Γ a)
    (w : Reduced n (env m a Γ) b z p) :
    ∃ y q, Reduced n (env m a Γ) t y q := by
  have c := x.allClean
  have g := x.allTrim
  induction s with
  | start => exact ⟨_,_,w⟩
  | see _ f ih =>
    obtain ⟨_,_,d⟩ := ih
    exact seen f d
  | reduce _ r ih =>
    obtain ⟨_,_,d⟩ := ih
    obtain ⟨_,j⟩ := r
    exact ⟨_,run c g d j⟩
  | supply _ h e ih =>
    obtain ⟨_,_,d⟩ := ih
    exact ⟨_,stable c g (d.trim g) (replace e d.forget (lookup h) (x.supplier h) c)⟩
  | copy _ _ h l e ih it =>
    obtain ⟨_,_,f⟩ := ih
    obtain ⟨_,_,d⟩ := it
    obtain ⟨_,v⟩ := shared .here f c (lookup h) (x.lock h l)
    exact ⟨_,stable c g (d.trim g) (copyAt e d.forget c (lookup h) (x.lock h l) v.forget)⟩
  | transfer _ _ _ h l i q le e iv iw it =>
    obtain ⟨_,_,f⟩ := iv
    obtain ⟨_,_,f'⟩ := iw
    obtain ⟨_,_,d⟩ := it
    obtain ⟨_,v⟩ := shared .here f c (lookup h) (x.lock h l)
    obtain ⟨_,v'⟩ := shared .here f' c (lookup h) (x.lock h l)
    have r := recover le (x.long i q) c (lookup i) (g _ (List.mem_of_getElem? (lookup i))) v v'
    exact ⟨_,stable c g (d.trim g) (replace e d.forget (lookup i) r c)⟩

theorem wrapStep (m : Nat) (s : Beta b p t) : ∃ q, Beta (wrap m b) q (wrap m t) := by
  induction m with
  | zero => exact ⟨_,s⟩
  | succ _ ih =>
    obtain ⟨_,d⟩ := ih
    exact ⟨_,.body d⟩

/-- Keep the original body together with one arbitrary observation.
The reverse implication erases that observation under all m binders. -/
theorem keep (s : Pool n m u b t) :
    Typable n (block m u (.app b.discard t)) ↔ Typable n (block m u b) := by
  constructor
  · intro w
    have step := Beta.root (b := b.shift) (u := t)
    rw [eraseArgument] at step
    obtain ⟨_,p⟩ := wrapStep m step
    obtain ⟨_,q⟩ := giveStep (u := u) m p
    exact w.step q
  · intro h
    obtain ⟨_,_,_,_,x,w⟩ := unpack h
    obtain ⟨_,_,d⟩ := common s x w
    exact x.pack (.app (.lam (d.forget.closed x.allClean) (w.forget.shift x.allClean)) d.forget)

theorem necessary (s : Pool n m u b t) (h : Typable n (block m u b)) :
    Typable n (block m u t) := by
  obtain ⟨_,_,_,_,x,w⟩ := unpack h
  obtain ⟨_,_,d⟩ := common s x w
  exact x.pack d.forget

end FrontierResearch.Overlap
