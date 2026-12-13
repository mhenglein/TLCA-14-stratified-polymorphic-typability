import FrontierResearch.ContactWalkExact

namespace FrontierResearch.Contact.Timing
open Ty Fixed Msg Reply Job

def plain : Msg → Prop
  | post _ (call _ _ _) => True
  | transmit _ _ _ => True
  | probe _ _ _ => True
  | _ => False

def Plain (s : Board) := ∀ m ∈ s, plain m

def point : Msg → Nat
  | probe _ _ _ => 0
  | _ => 1

def points (s : Board) := (s.map point).sum

def PlanState (n : Nat) (q : List Job) (s : Board) :=
  ∃ v, Proper n v ∧ Plans n v q ∧ Strong n v s

theorem plainMove (h : plain m) : plain (move m) := by
  cases m with
  | post x u => cases u <;> simp [plain,move] at h ⊢
  | probe i d x => simp [plain,move]
  | transmit ks x y => simp [plain,move]
  | replay ks x r y => simp [plain] at h ⊢

theorem plainMap (h : Plain s) : Plain (s.map move) := by
  intro m q
  obtain ⟨u,p,rfl⟩ := List.mem_map.mp q
  exact plainMove (h _ p)

theorem plainGuard : Plain (guard ks d xs) := by
  intro m h
  simp only [guard,List.mem_flatMap,List.mem_map] at h
  obtain ⟨i,_,x,_,rfl⟩ := h
  simp [plain]

theorem plainAppend (h : Plain s) (g : Plain t) : Plain (s ++ t) := by
  intro m p
  exact (List.mem_append.mp p).elim (h m) (g m)

theorem plainProtect (h : Plain s) : Plain (protect js e s) := by
  exact plainAppend plainGuard (plainMap h)

theorem plainCons : Plain (m :: s) ↔ plain m ∧ Plain s := by
  simp [Plain]

theorem stepPlain (h : Plain s) (a : Step js ks j q s r b) : Plain b := by
  cases a with
  | var _ => exact plainCons.mpr ⟨by simp [plain],plainProtect h⟩
  | lambda => exact plainCons.mpr ⟨by simp [plain],plainProtect h⟩
  | beta => exact plainCons.mpr ⟨by simp [plain],plainProtect h⟩
  | apply =>
    apply plainCons.mpr
    refine ⟨by simp [plain],?_⟩
    apply plainCons.mpr
    exact ⟨by simp [plain],plainAppend plainGuard (plainProtect h)⟩

theorem pointMove (m : Msg) : point (move m) = point m := by
  cases m with
  | post x u => cases u <;> rfl
  | probe i d x => rfl
  | transmit ks x y => rfl
  | replay ks x r y => rfl

theorem pointsMapMove : points (s.map move) = points s := by
  unfold points
  rw [List.map_map]
  change (s.map (point ∘ move)).sum = (s.map point).sum
  induction s with
  | nil => rfl
  | cons m s ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [show (point ∘ move) m = point m from pointMove m,ih]

theorem pointsAppend : points (s ++ t) = points s + points t := by
  simp [points]

theorem pointsGuard : points (guard ks d xs) = 0 := by
  have row (i : Nat) (ys : List Nat) : points (ys.map (probe i d)) = 0 := by
    unfold points
    rw [List.map_map]
    change (ys.map (point ∘ probe i d)).sum = 0
    induction ys with
    | nil => rfl
    | cons x xs ih => simp [point,ih]
  induction ks with
  | nil => rfl
  | cons i ks ih =>
    rw [show guard (i :: ks) d xs = xs.map (probe i d) ++ guard ks d xs by rfl,
      pointsAppend,row i xs,ih]

theorem loadPush : load (push q) = load q := by
  simpa [push] using (loadShift (q := q) (f := up))

theorem pointsProtect : points (protect js e s) = points s := by
  rw [protect,pointsAppend,pointsGuard,pointsMapMove]
  simp

theorem pointsCons : points (m :: s) = point m + points s := by
  simp [points]

theorem stepBound (h : points s + 2 * (loadJob j + load q) ≤ 2 * nodes t)
    (a : Step js ks j q s r b) : points b + 2 * load r ≤ 2 * nodes t := by
  cases a <;> simp only [pointsCons,pointsProtect,pointsAppend,pointsGuard,
    loadPush,loadCons,loadJob,nodes,point] at * <;> omega

theorem costMem {v : Val} {s : Board} {m : Msg} (h : m ∈ s) :
    fee v m ≤ cost v s := by
  induction s with
  | nil => contradiction
  | cons u s ih =>
    rw [costCons]
    by_cases e : m = u
    · subst u; omega
    · have hm : m ∈ s := (List.mem_cons.mp h).resolve_left e
      exact Nat.le_trans (ih hm) (Nat.le_add_left _ _)

theorem endsMass (h : Strong n v s) :
    ∀ {k x}, mass (v x) < k → Walk.ends s k x = true := by
  intro k
  induction k with
  | zero => intro x z; omega
  | succ k ih =>
    intro x z
    rw [Walk.ends,List.all_eq_true]
    intro u q
    cases u with
    | star | token => rfl
    | call ks a b =>
      have e := h (post x (call ks a b)) (Walk.posted.mp q)
      simp only [Good] at e
      have pm := pairMass e.2.2
      have pa := positive (v a)
      have pb := positive (v b)
      apply Bool.and_eq_true_iff.mpr
      exact ⟨ih (by omega),ih (by omega)⟩

theorem endsNoCall (h : Strong n v s) (hc : cost v s < k) :
    ∀ x, Walk.ends s k x = true := by
  intro x
  by_cases call : ∃ ks a b, post x (call ks a b) ∈ s
  · obtain ⟨ks,a,b,q⟩ := call
    have e := costMem (v := v) q
    simp only [fee] at e
    exact endsMass h (Nat.lt_of_le_of_lt e hc)
  · cases k with
    | zero => omega
    | succ k =>
      rw [Walk.ends,List.all_eq_true]
      intro u q
      cases u with
      | call ks a b => exact (call ⟨ks,a,b,Walk.posted.mp q⟩).elim
      | token | star => rfl

theorem readyCost (p : Proper n v) (h : Strong n v s) (hc : cost v s < k) :
    Walk.ready s k = true := by
  have ends : ∀ x, Walk.ends s k x = true := endsNoCall h hc
  have safe := h.safe p
  apply List.all_eq_true.mpr
  intro m q
  cases m with
  | post x u => exact ends x
  | probe i d x => exact Walk.enoughProbe (ends x) (safe.probes q)
  | transmit | replay => rfl

theorem stepMoved (a : Step js ks j q s r b) :
    ∀ m ∈ s, move m ∈ b := by
  intro m h
  cases a with
  | var _ =>
    exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map_of_mem (f := move) h))
  | lambda =>
    exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map_of_mem (f := move) h))
  | beta =>
    exact List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map_of_mem (f := move) h))
  | apply =>
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_append_right _
        (List.mem_map_of_mem (f := move) h))))

theorem endsBack (st : Step js ks j q s r b) :
    ∀ {k x}, Walk.ends b (k+1) (up x) = true →
      Walk.ends s (k+1) x = true := by
  intro k
  induction k with
  | zero =>
    intro x all
    rw [Walk.ends,List.all_eq_true]
    intro u q
    cases u with
    | token | star => rfl
    | call ks a c =>
      have moved := stepMoved st (post x (call ks a c)) (Walk.posted.mp q)
      rw [Walk.ends,List.all_eq_true] at all
      have e' := all _ (Walk.posted.mpr moved)
      have bad : False := by
        simp [Walk.ends] at e'
      exact bad.elim
  | succ k ih =>
    intro x all
    rw [Walk.ends,List.all_eq_true]
    intro u q
    cases u with
    | token | star => rfl
    | call ks a c =>
      have moved := stepMoved st (post x (call ks a c)) (Walk.posted.mp q)
      rw [Walk.ends,List.all_eq_true] at all
      have e' := all _ (Walk.posted.mpr moved)
      have eac := Bool.and_eq_true_iff.mp e'
      exact Bool.and_eq_true_iff.mpr ⟨ih (x := a) eac.1,ih (x := c) eac.2⟩

theorem readyBack (p : Proper n v) (h : Strong n v s)
    (a : Step js ks j q s r b) (all : ∀ x, Walk.ends b k x = true)
    (posk : 0 < k) : Walk.ready s k = true := by
  have es : ∀ x, Walk.ends s k x = true := by
    obtain ⟨k',rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt posk)
    intro x
    exact endsBack a (all (up x))
  have safe := h.safe p
  apply List.all_eq_true.mpr
  intro m q
  cases m with
  | post x u => exact es x
  | probe i d x => exact Walk.enoughProbe (es x) (safe.probes q)
  | transmit | replay => rfl

theorem contacts (pos : 1 ≤ n) :
    ∀ k {v : Val} {s : Board}, cost v s < k → Proper n v → Strong n v s →
      Walk.run n k [] s = true ∧ ∀ x, Walk.ends s k x = true := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro v s hc p h
    cases k with
    | zero => omega
    | succ k =>
      have ready : Walk.ready s (k+1) = true := readyCost p h (by omega)
      cases e : Walk.pick s with
      | none =>
        refine ⟨by simp [Walk.run,e,ready],endsNoCall h (by omega)⟩
      | some y =>
        obtain ⟨m,t,u⟩ := y
        obtain ⟨perm,ch⟩ := Walk.selected e
        obtain ⟨b,f,ans,w,eq,pw,hw,lt⟩ := respond pos p h perm ch
        have lt0 : cost w b < cost v s := by
          calc
            cost w b < cost (clear n (base s) v) (m :: t) := lt
            _ = cost v (m :: t) := clearCost n (base s)
            _ = cost v s := (costPerm perm v).symm
        have lt' : cost w b < k := by omega
        have rrec := ih k (by omega) lt' pw hw
        have member := Walk.actionComplete ch ans
        refine ⟨?_,endsNoCall h (by omega)⟩
        rw [Walk.run.eq_def,Bool.and_eq_true]
        refine ⟨ready,?_⟩
        simp only [e,List.any_eq_true]
        exact ⟨b,member,rrec.1⟩

end FrontierResearch.Contact.Timing
