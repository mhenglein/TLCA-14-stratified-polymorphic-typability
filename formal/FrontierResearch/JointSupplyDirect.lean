import FrontierResearch.JointSupplyUpper

namespace FrontierResearch.JointSupply
open Term Ty MixedLower

theorem Compiled.read (h : Compiled p m ts es) (v : Env (p+2) (From (p+2)) (plain m) Γ a)
    (c : Clean (.scope 0) Γ) (g : TrimEnv (p+2) Γ)
    (w : ∀ t ∈ ts, ∃ y q, Reduced (p+2) Γ t y q) :
    ∀ e ∈ es, ∃ z, Read (p+2) a e z := by
  induction h with
  | nil => simp
  | cons x _ ih =>
    obtain ⟨⟨_,_,d⟩,k⟩ := List.forall_mem_cons.mp w
    exact List.forall_mem_cons.mpr ⟨⟨_,(x.lower v c g d).1⟩,ih k⟩

theorem Compiled.build (h : Compiled p m ts es) (v : Env (p+2) (To p) (plain m) Γ a)
    (c : Clean (.scope 0) Γ) (w : ∀ e ∈ es, ∃ z, Read (p+2) a e z) :
    Deriv (p+2) Γ (.lam (ts.foldr (fun t f => .app f t.shift) (.var 0))) (.arr bottom bottom) := by
  have cl : Closed bottom := Nat.zero_lt_one
  apply Deriv.lam cl
  induction h with
  | nil => exact .var rfl
  | cons x _ ih =>
    obtain ⟨⟨_,d⟩,k⟩ := List.forall_mem_cons.mp w
    have z := x.upper v c d
    exact .app (fromLeaf (ih k) (by omega) ⟨z.closed c,cl⟩) (z.shift c)

theorem member {ts : List Term} (h : t ∈ ts) :
    Overlap.Find t (.lam (ts.foldr (fun u f => .app f u.shift) (.var 0))) := by
  apply Overlap.Find.under
  induction ts with
  | nil => contradiction
  | cons u ts ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact .arg .here
    · exact .fn (ih h)

theorem direct {r : Nat → Nat} (h : Compiled (n-2) m ts es)
    (pos : 2 ≤ n) (l : ∀ i, i < m → n ≤ r i+1) :
    Typable n (original m r ts) ↔ test n r es := by
  rw [← pass_iff (by omega) l]
  obtain ⟨p,rfl⟩ : ∃ p, n=p+2 := ⟨n-2,by omega⟩
  change Compiled p m ts es at h
  constructor
  · intro d
    unfold original at d
    obtain ⟨Γ,a,_,_,x,w⟩ := Overlap.unpack d
    have g := seeds l x
    have z : Env (p+2) (From (p+2)) (plain m) (Word.env m a Γ)
        (fun i => witness (p+2) (a i.val)) :=
      ⟨fun i => (g i).1,g.present,fun i => ⟨_,Word.lookup i.isLt,rfl⟩⟩
    exact ⟨_,g,h.read z x.allClean x.allTrim (fun _ u => Overlap.seen (member u) w)⟩
  · rintro ⟨a,g,u⟩
    apply assemble (a := a) g
    intro Γ c v
    have z : Env (p+2) (To p) (plain m) Γ a := by
      refine ⟨fun i => (g i).1,Seed.present g,?_⟩
      intro i
      exact ⟨_,v i,rfl⟩
    exact ⟨_,h.build z c u⟩

theorem agreement {r : Nat → Nat} (h : Compiled (n-2) m ts es)
    (pos : 2 ≤ n) (l : ∀ i, i < m → n ≤ r i+1) :
    Contact.Local.decideTerm n (original m r ts) = true ↔ test n r es :=
  (Contact.Local.exactDecision (by omega) _).trans (direct h pos l)

end FrontierResearch.JointSupply
