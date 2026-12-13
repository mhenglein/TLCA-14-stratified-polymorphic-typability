import FrontierResearch.Local
namespace FrontierResearch.Pattern
open Layout Ty

variable {X : Type} {f : X → Ty} {u c b : X}

theorem splitBuild {a : Ty} (h : a.ok (.scope (d+1))) (e : f c = a)
    (r : f b = openAt (f u) d a) : (place (.scope d) d u c b (paths d a)).Real f := by
  induction a generalizing d X with
  | atom =>
    simp only [paths,place,realPair,realTie,realTest]
    rw [e,r]; exact ⟨rfl,True.intro⟩
  | ref i =>
    rw [paths]
    split
    · rename_i t; subst i; simp [place,Tag.read,r,e,openAt]
    · rename_i ne
      simp only [place,realPair,realTie,realTest,e,r,openAt,if_neg ne]
      have := show i < d+1 from h
      exact ⟨True.intro, show i < d by omega⟩
  | arr a w l m =>
    rw [paths]
    split
    · rename_i z
      have j := zero h (by simp [level,forkCost,z])
      simp [place,e,r,(unchanged (u := f u) j).1,j]
    · simp only [place,realHide,realPair,realTag,Tag.read,add_none,add_some]
      refine ⟨a,openAt (f u) d a,w,openAt (f u) d w,e,r,?_,?_⟩
      · exact l h.1 rfl rfl
      · exact m h.2 rfl rfl
  | all a p =>
    rw [paths]
    split
    · rename_i z
      have j := zero h z
      simp [place,e,r,(unchanged (u := f u) j).1,j]
    · simp only [place,realHide,realPair,realTag,Tag.read,add_none,add_some]
      refine ⟨a,openAt (f u) (d+1) a,e,r,?_⟩
      exact p (d := d+1) h rfl rfl

theorem freshDepth {w : Ty} (q : depth x w = 0) : w.ok (.fresh x) := by
  induction w with
  | atom i => simp [depth] at q; exact q
  | ref => trivial
  | arr _ _ i j =>
    simp only [depth,forkCost] at q
    split at q <;> try omega
    exact ⟨i (by omega),j (by omega)⟩
  | all _ i => exact i q

theorem joinBuild {a : Ty} (h : a.ok (.scope d)) (v : f u = .atom x)
    (e : f c = a.close x d) (r : f b = a) :
    (place (.fresh x) d u c b (paths d (a.close x d))).Real f := by
  induction a generalizing d X with
  | atom i =>
    by_cases ne : x = i
    · subst i; simp [e,r,v,paths,close,place,Tag.read]
    · simp [e,r,paths,close,ne,place,ok,Guard.atomOK]
  | ref i =>
    have ne := Nat.ne_of_gt (show i < d from h)
    simp [e,r,paths,close,ne,place,ok,Guard.refOK]
  | arr a w l m =>
    rw [close,paths]
    split
    · rename_i z
      have q : depth x (.arr a w) = 0 := by
        rw [levelClose h.1,levelClose h.2] at z
        rw [depth,forkCost,if_pos z]
      have fresh := freshDepth q
      simp [place,e,r,noClose fresh,fresh]
    · simp only [place,realHide,realPair,realTag,Tag.read,add_none,add_some]
      refine ⟨a.close x d,a,w.close x d,w,e,r,?_,?_⟩
      · exact l h.1 v rfl rfl
      · exact m h.2 v rfl rfl
  | all a p =>
    rw [close,paths]
    split
    · rename_i z
      rw [levelClose (d := d+1) (a := a) h] at z
      have fresh : a.all.ok (.fresh x) := freshDepth z
      simp [place,e,r,noClose fresh,fresh]
    · simp only [place,realHide,realPair,realTag,Tag.read,add_none,add_some]
      refine ⟨a.close x (d+1),a,e,r,?_⟩
      exact p (d := d+1) h v rfl rfl

end FrontierResearch.Pattern
