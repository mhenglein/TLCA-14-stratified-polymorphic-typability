import FrontierResearch.OverlayPair

namespace FrontierResearch.Overlay
open Term Ty Hide

def core := Term.app (Universal.call (.var 0) (first 1)) (Universal.call (.var 0) Universal.last)
def receiver := arm core
def input (n k : Nat) (w : Term) := Universal.item n (head k) (arm w)

theorem form : Scoped 0 receiver ∧ Final receiver := by
  have f : Final (.lam core) := Universal.form.2
  exact armForm Universal.form.1 (fun _ _ b => f (.body b))

theorem inputForm (h : Scoped 0 (arm w) ∧ Final (arm w)) :
    Scoped 0 (input n k w) ∧ Final (input n k w) :=
  Universal.preserved (ManyCalls.receiver 1 k).1 h.1 (ManyCalls.receiver 1 k).2 h.2

theorem observe (pos : 2 ≤ n) :
    Typable n (.app (arm w) t) ↔ Typable n (.app (.lam w) t) := by
  constructor
  · intro h
    obtain ⟨Γ,a,_,_,v,x⟩ := Overlap.unpack (m := 1) (u := fun _ => t) (b := row [w]) h
    obtain ⟨_,_,y⟩ := Overlap.seen (JointSupply.member (List.mem_singleton_self w)) x
    exact v.pack y.forget
  · intro h
    obtain ⟨Γ,a,_,_,v,x⟩ := Overlap.unpack (m := 1) (u := fun _ => t) (b := w) h
    exact v.pack (buildRow (ts := [w]) pos v.allClean
      (by intro z hz; cases List.mem_singleton.mp hz; exact ⟨_,x.forget⟩))

theorem observeAt (pos : 2 ≤ n) (s : Scoped 0 t) (h : Typable n (.app Universal.receiver t)) :
    Deriv n [] (.app receiver t) answer := by
  obtain ⟨Γ,a,q,_,v,x⟩ := Overlap.unpack (m := 1) (u := fun _ => t) (b := core) h
  obtain ⟨_,d⟩ := v.atSlot 0 (by decide)
  have r : Deriv n [] t (a 0) := by
    simpa using cutEnv d.forget ((scopedIff _).mp s)
  have f : Deriv n [a 0] core q := by
    have p : Scoped 1 core := Universal.form.1
    have y := cutEnv x.forget ((scopedIff _).mp p)
    simpa [Word.env] using y
  exact .app (armType pos (r.closed (by simp [Clean])) f) r

theorem transport (pos : 2 ≤ n) :
    Uniform.Joint n Universal.receiver (Universal.item n h u) (Universal.item n h v) ↔
    Uniform.Joint n h u v := by
  have e := Universal.exact (g := [(0,0),(1,0)]) (h := h)
    (v := fun i => if i.1 = 0 then u else v) pos (by simp)
  simpa [ManyCalls.Joint,Uniform.Joint] using e

theorem fixed (pos : 2 ≤ n) (le : n ≤ k+1) :
    Typable n (.app receiver (gate k (input n k (left k)) (input n k (right t)))) ↔
      Typable n t := by
  exact (observe pos).trans ((two pos le).trans ((transport pos).trans
    ((two pos le).symm.trans (together pos le))))

theorem fixedApart (pos : 2 ≤ n) (le : n ≤ k+1) (t) :
    Deriv n [] (gate k (.app receiver (input n k (left k)))
      (.app receiver (input n k (right t)))) answer := by
  have c : Ready n [] := ⟨by simp [Clean],by simp [TrimEnv]⟩
  have m : Trim n answer := by simp [answer,bottom,Trim,level] <;> omega
  obtain ⟨l,r⟩ := (gateIff pos le c m).mp (apart pos k t)
  exact share pos k c.clean
    (observeAt pos (inputForm (leftForm k)).1
      ((Universal.application pos).mpr ⟨[],_,c.clean,l⟩))
    (observeAt pos (inputForm (rightForm t)).1
      ((Universal.application pos).mpr ⟨[],_,c.clean,r⟩))

theorem controls (pos : 2 ≤ n) (le : n ≤ k+1) :
    Typable n (.app receiver (gate k (input n k (left k)) (input n k (right ident)))) ∧
    ¬ Typable n (.app receiver (gate k (input n k (left k)) (input n k (right (.app dup dup))))) :=
  ⟨(fixed pos le).mpr ⟨[],_,by simp [Clean],identityType n⟩,
    fun d => noLoop _ ((fixed pos le).mp d)⟩

end FrontierResearch.Overlay
