import Lax715214Proofs.Apart

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

/-- Finite test for juxtaposing two frames. All its quantifiers
range over data carried by the frames themselves. -/
def AddFrame (E : Edges) (V X Y A B : Vertices) (f g h : Frame) :=
  Parts (A ∪ B) h.keys ∧ restrict h.keys A = f.keys ∧ restrict h.keys B = g.keys ∧
  Combine E V X Y A B f g h ∧
  Expectations E V X A B f g h ∧ Expectations E V Y B A g f h ∧
  Apart E V X A B f g h ∧ Apart E V Y B A g f h ∧
  ∀ K ∈ h.keys, f.room (K ∩ A) + g.room (K ∩ B) ≤ h.room K

namespace Joint
variable (s : Joint E L V V X Y A B Q f g h)
    (out : Outside E V (X ∪ Y) Q h)
    (a : Apart E V X A B f g h) (u : Bound E X A Q f) (v : Bound E Y B Q g)
include s out a u v

theorem degree (t : T ∈ hidden Q X A) : (redSet E (near Q (X ∪ Y)) T).card ≤ 2 := by
  apply le_trans _ (u.degree _ t)
  apply card_le_card
  intro U r
  obtain ⟨z,n,e⟩ := mem_redSet.mp r
  rcases near_or_far (mem_near.mp z).1 X with m|k
  · exact mem_redSet.mpr ⟨m,n,e⟩
  exact False.elim (s.clean out a u v t z k e)

theorem charge (t : T ∈ near Q (A ∪ B)) :
    (redSet E (hidden Q X A) T).card ≤ f.room (T ∩ A) := by
  rcases near_or_far (mem_near.mp t).1 X with n|k
  · exact u.room T ((s.left.meets (s.dis.mono_right s.right.sub) t).mpr (mem_near.mp n).2)
  have z := near_mono Q (s.left.sum s.right s.dis).sub t
  rw [red_none (fun _ m e => s.clean out a u v m z k e.symm)]
  simp

theorem bound (b : Apart E V Y B A g f h)
    (room : ∀ K ∈ h.keys, f.room (K ∩ A) + g.room (K ∩ B) ≤ h.room K) :
    Bound E (X ∪ Y) (A ∪ B) Q h := by
  have rev : Outside E V (Y ∪ X) Q h := by rw [union_comm];exact out
  refine ⟨?_,?_,?_⟩
  · intro T t x hx
    obtain ⟨D,d,xd⟩ := mem_flat.mp hx
    obtain ⟨d,l⟩ := mem_far.mp d
    rw [s.left.hidden_union s.right s.dis] at t
    rcases mem_union.mp t with p|p
    · exact u.uniform _ p _ (mem_flat.mpr
        ⟨D,mem_far.mpr ⟨d,l.mono_right subset_union_left⟩,xd⟩)
    exact v.uniform _ p _ (mem_flat.mpr
      ⟨D,mem_far.mpr ⟨d,l.mono_right subset_union_right⟩,xd⟩)
  · intro T t
    rw [s.left.hidden_union s.right s.dis] at t
    rcases mem_union.mp t with p|p
    · exact s.degree out a u v p
    rw [union_comm]
    exact s.swap.degree rev b v u p
  intro T t
  rw [s.left.hidden_union s.right s.dis,red_card_union _ (s.left.hidden_disj s.dis B)]
  have l := room _ (s.keys.symm ▸ near_key t)
  rw [key_inter _ subset_union_left,key_inter _ subset_union_right] at l
  exact (Nat.add_le_add (s.charge out a u v t)
    (s.swap.charge rev b v u (by rw [union_comm]; exact t))).trans l

end Joint

theorem AddFrame.seam (op : AddFrame E V X Y A B f g h) (d : Disjoint X Y) (ax : A ⊆ X)
    (by' : B ⊆ Y) (u : Real E L V X A P f) (v : Real E L V Y B Q g) :
    Seam X Y A B P Q h.keys :=
  ⟨d,⟨u.parts,ax,u.inside.keys.symm.trans op.2.1.symm⟩,
    ⟨v.parts,by',v.inside.keys.symm.trans op.2.2.1.symm⟩,op.1⟩

theorem AddFrame.sound (op : AddFrame E V X Y A B f g h) (sub : X ∪ Y ⊆ V)
    (d : Disjoint X Y) (ax : A ⊆ X) (by' : B ⊆ Y)
    (u : Real E L V X A P f) (v : Real E L V Y B Q g) :
    Real E L V (X ∪ Y) (A ∪ B) (glue P Q A B h.keys) h := by
  have seam := op.seam d ax by' u v
  obtain ⟨_,_,_,join,ex,ey,ap,bp,c⟩ := op
  have m := seam.marked
  have n := seam.marked_right
  have p := seam.parts
  have j : Joint E L V (X ∪ Y) X Y A B (glue P Q A B h.keys) f g h :=
    ⟨p,sub,d,m,n,(view_iff p subset_union_left m).mpr (seam.project.symm ▸ u.inside),
      (view_iff p subset_union_right n).mpr (seam.project_right.symm ▸ v.inside),
      seam.restrict_keys.symm⟩
  refine ⟨p,?_,?_⟩
  · have z := (view_iff p Subset.rfl (m.sum n d)).mp (j.combine.mp join)
    rwa [p.restrict_self] at z
  intro R r eq rm out
  have l : Marked R X A := rm.down (eq.symm ▸ m) d by'
  have l' : Marked R Y B := by
    rw [union_comm X,union_comm A] at rm
    rw [union_comm X] at eq
    exact rm.down (eq.symm ▸ n) d.symm ax
  have lx : restrict R X = P := by
    rw [← seam.project,← eq,restrict_restrict _ subset_union_left]
  have ly : restrict R Y = Q := by
    rw [← seam.project_right,← eq,restrict_restrict _ subset_union_right]
  have k : Joint E L V V X Y A B R f g h :=
    ⟨r,sub,d,l,l',(view_iff r (subset_union_left.trans sub) l).mpr (lx.symm ▸ u.inside),
      (view_iff r (subset_union_right.trans sub) l').mpr (ly.symm ▸ v.inside),
      by rw [← restrict_restrict _ rm.sub,eq,seam.restrict_keys]⟩
  have yo : Outside E V (Y ∪ X) R h := by rw [union_comm];exact out
  exact k.bound out ap (u.sound _ r lx l ((k.expectations out).mp ex))
    (v.sound _ r ly l' ((k.swap.expectations yo).mp ey)) bp c

end
end Lax715214Proofs
