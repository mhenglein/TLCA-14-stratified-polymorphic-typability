import FrontierResearch.ManyCallsLimit

namespace FrontierResearch.Universal
open Term Ty Difference ManyCalls

/-- The outer variable occurs twice. Each use has the same first
input. The second inputs choose opposite components. -/
def last := Term.lam (.lam (.var 0))
def call (r q : Term) := Term.app (.app r (first 2)) q
def receiver := Term.lam (.app (call (.var 0) (first 1)) (call (.var 0) last))

def send (q a b : Term) := Term.app (.app q a) b
def pair (h v : Term) := Term.lam (send (.var 0) h.shift v.shift)
def high (h v : Term) := (pair h v).discard

theorem moveHead (s : Steps j h t) (d : Joint n h g v) : Joint n t g v := by
  induction s with
  | nil => exact d
  | cons step _ ih =>
    obtain ⟨Γ,_,_,c,f,x⟩ := d
    obtain ⟨_,p⟩ := normalize f c
    refine ih ⟨_,_,_,pruneClean c,p.contract (pruneClean c) step,?_⟩
    intro e he
    obtain ⟨_,r⟩ := normalize (x e he) c
    exact r.forget

theorem chooseFirst (a b : Term) : Steps 2 (send (first 1) a b) a := by
  refine .cons (.fn .root) (.cons .root ?_)
  change Steps 0 (a.shift.subst (single b)) a
  rw [eraseArgument]; exact .nil

theorem chooseLast (a b : Term) : Steps 2 (send last a b) b :=
  .cons (.fn .root) (.cons .root .nil)

theorem readPair (h v q : Term) : Steps 2 (call (high h v) q) (send q h v) := by
  refine .cons (.fn .root) ?_
  rw [eraseArgument]
  refine .cons .root ?_
  simp only [send,subst,eraseArgument,single]
  exact .nil

/-- A fixed number of steps per entry suffices. Addresses and
intermediate terms can depend on the entry. -/
theorem moveEntries (s : ∀ e, Steps j (v e) (w e)) (d : Joint n h g v) :
    Joint n h g w := by
  induction j generalizing v with
  | zero =>
    have stop {x y : Term} (p : Steps 0 x y) : x = y := by cases p; rfl
    have eq : v = w := funext fun e => stop (s e)
    rwa [← eq]
  | succ j ih =>
    have one e : ∃ t, (∃ p, Beta (v e) p t) ∧ Steps j t (w e) := by
      cases s e with | cons b q => exact ⟨_,⟨_,b⟩,q⟩
    let m e := (one e).choose
    have mid : Joint n h g m := advance d fun e _ => (one e).choose_spec.1
    exact ih (fun e => (one e).choose_spec.2) mid

/-- The function occurrence uses just one chosen entry. The other
occurrence may choose freely, retaining the application domain. -/
theorem readHigh (mem : i ∈ g) (ok : Joint n receiver g (fun e => high h (v e))) :
    Joint n h g v := by
  obtain ⟨Γ,a,b,c,d,u⟩ := ok
  obtain ⟨_,p⟩ := normalize d c
  obtain ⟨_,body⟩ := Relay.bodyAt p
  obtain ⟨_,_,l,r⟩ := appParts body.forget
  have q e he := (normalize (u e he) c).choose_spec.forget
  have cc := pruneClean (n := n) c
  have z := l.plug (q i mem) cc
  have res : Joint n (call (high h (v i)) (first 1)) g
      (fun e => call (high h (v e)) last) :=
    ⟨_,_,_,cc,z,fun e he => r.plug (q e he) cc⟩
  have a : Joint n h g (fun e => call (high h (v e)) last) :=
    moveHead (chooseFirst _ _) (moveHead (readPair ..) res)
  have b : Joint n h g (fun e => send last h (v e)) := moveEntries (fun _ => readPair ..) a
  exact moveEntries (fun _ => chooseLast ..) b

end FrontierResearch.Universal
