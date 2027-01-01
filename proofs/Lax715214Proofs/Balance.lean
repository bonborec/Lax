import Lax715214Proofs.Gluing

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {V X Y A B T U K : Vertices} {P Q L R : Family}

theorem Marked.hidden_far (m : Marked R X A) (d : Disjoint X Y) (h : T ∈ hidden R X A) :
    T ∈ far R Y :=
  mem_far.mpr ⟨(mem_hidden.mp h).1,d.mono_left (m.pure h)⟩

theorem Marked.hidden_disj (m : Marked R X A) (d : Disjoint X Y) (B : Vertices) :
    Disjoint (hidden R X A) (hidden R Y B) := by
  refine disjoint_left.mpr fun T t u => ?_
  exact near_not_far (mem_far.mp u).1 (m.hidden_far d t)

theorem Marked.hidden_add (m : Marked R X A) (d : Disjoint X Y) (b : B ⊆ Y) :
    hidden R X A ⊆ hidden R (X ∪ Y) (A ∪ B) := by
  intro T t
  obtain ⟨u,n,l⟩ := mem_hidden.mp t
  exact mem_hidden.mpr ⟨u,n.mono (inter_subset_inter Subset.rfl subset_union_left),
    disjoint_union_right.mpr ⟨l,d.mono (m.pure t) b⟩⟩

theorem Marked.hidden_union (m : Marked R X A) (n : Marked R Y B) (d : Disjoint X Y) :
    hidden R (X ∪ Y) (A ∪ B) = hidden R X A ∪ hidden R Y B := by
  refine Subset.antisymm ?_ (union_subset (m.hidden_add d n.sub)
    (by rw [union_comm X,union_comm A]; exact n.hidden_add d.symm m.sub))
  intro T t
  obtain ⟨u,⟨x,hx⟩,l⟩ := mem_hidden.mp t
  obtain ⟨xt,xy⟩ := mem_inter.mp hx
  rcases mem_union.mp xy with a|b
  · exact mem_union_left _ (mem_hidden.mpr ⟨u,⟨x,mem_inter.mpr ⟨xt,a⟩⟩,l.mono_right subset_union_left⟩)
  exact mem_union_right _ (mem_hidden.mpr ⟨u,⟨x,mem_inter.mpr ⟨xt,b⟩⟩,l.mono_right subset_union_right⟩)

theorem Marked.sum (m : Marked R X A) (n : Marked R Y B) (d : Disjoint X Y) :
    Marked R (X ∪ Y) (A ∪ B) := by
  refine ⟨union_subset_union m.sub n.sub,?_⟩
  intro T t
  rw [m.hidden_union n d] at t
  exact (mem_union.mp t).elim (fun h => (m.pure h).trans subset_union_left)
    (fun h => (n.pure h).trans subset_union_right)

theorem Marked.meets (m : Marked R X A) (d : Disjoint X B)
    (t : T ∈ near R (A ∪ B)) : T ∈ near R A ↔ (T ∩ X).Nonempty := by
  refine ⟨fun a => (mem_near.mp (near_mono R m.sub a)).2,fun h => ?_⟩
  obtain ⟨u,x,hx⟩ := mem_near.mp t
  rcases near_or_hidden (mem_near.mpr ⟨u,h⟩) A with a|f
  · exact a
  obtain ⟨xt,xa⟩ := mem_inter.mp hx
  exact False.elim ((mem_union.mp xa).elim (disjoint_left.mp (mem_hidden.mp f).2.2 xt)
    (disjoint_left.mp d (m.pure f xt)))

theorem Marked.restore (p : Parts V R) (sub : X ∪ Y ⊆ V) (m : Marked R X A)
    (n : Marked R Y B) (d : Disjoint X Y) :
    glue (restrict R X) (restrict R Y) A B (restrict R (A ∪ B)) = restrict R (X ∪ Y) := by
  have s := marked_seam p sub d m.sub n.sub
  have key (T) (t : T ∈ near R (A ∪ B)) :
      together (restrict R X) (restrict R Y) A B (T ∩ (A ∪ B)) = T ∩ (X ∪ Y) := by
    have b : portion (restrict R Y) B (T ∩ (A ∪ B)) = T ∩ Y := by
      rw [union_comm A B] at t ⊢
      exact marked_portion p (subset_union_right.trans sub) n (d.symm.mono_right m.sub) t
    rw [together,b,marked_portion p (subset_union_left.trans sub) m (d.mono_right n.sub) t,
      inter_union_distrib_left]
  apply s.parts.ext (p.project sub)
  intro x hx
  obtain ⟨T,t,xt⟩ := p.cover (sub hx)
  rw [p.restrict_eq sub hx,p.block_eq t xt]
  have z := mem_inter.mpr ⟨xt,hx⟩
  apply s.parts.block_eq _ z
  rcases near_or_hidden (mem_near.mpr ⟨t,⟨_,z⟩⟩) (A ∪ B) with a|f
  · exact mem_glue.mpr (.inr (.inr ⟨_,near_key a,key T a⟩))
  rw [inter_eq_left.mpr ((m.sum n d).pure f)]
  rw [m.hidden_union n d,m.hidden_eq,n.hidden_eq] at f
  exact mem_union_left _ f

theorem Seam.balance (s : Seam X Y A B P Q L) :
    (glue P Q A B L).card + (restrict L A).card + (restrict L B).card =
      P.card + Q.card + L.card := by
  have m := s.marked
  have n := s.marked_right
  have count := s.parts.card_far (A ∪ B)
  have both := m.sum n s.dis
  have h : hidden (glue P Q A B L) (X ∪ Y) (A ∪ B) = far (glue P Q A B L) (A ∪ B) := by
    rw [hidden,s.parts.near_all]
  rw [← h,m.hidden_union n s.dis,card_union_of_disjoint (m.hidden_disj s.dis B),
    m.hidden_eq,n.hidden_eq,s.project,s.project_right,s.restrict_keys] at count
  rw [← s.left.keys,← s.right.keys]
  have := s.left.parts.card_far A
  have := s.right.parts.card_far B
  omega

/-- Exact accounting for the drop in the number of blocks during
a joint move. Only names and transition flags are consulted. -/
def Compatible (A B : Vertices) (L L' : Family) (p q g : ℕ) :=
  Refines L L' ∧ L.card + p + q + (restrict L' A).card + (restrict L' B).card ≤
    L'.card + g + (restrict L A).card + (restrict L B).card

theorem Seam.advance {P' Q' L' : Family} {a b c : ℕ} (s : Seam X Y A B P Q L)
    (s' : Seam X Y A B P' Q' L') (p : Advance P P' a) (q : Advance Q Q' b)
    (sync : Compatible A B L L' a b c) :
    Advance (glue P Q A B L) (glue P' Q' A B L') c :=
  ⟨s.refines s' p.1 q.1 sync.1,by
    have := s.balance
    have := s'.balance
    have := p.2
    have := q.2
    have := sync.2
    omega⟩

theorem Seam.silent_left {P' : Family} (s : Seam X Y A B P Q L)
    (s' : Seam X Y A B P' Q L) (p : Move P P') :
    Move (glue P Q A B L) (glue P' Q A B L) := by
  apply Advance.move _ s.parts s'.parts (le_refl 1)
  exact s.advance s' (p.advance s.left.parts) (.refl _ 0) ⟨.refl _,by omega⟩

theorem Seam.silent_right {Q' : Family} (s : Seam X Y A B P Q L)
    (s' : Seam X Y A B P Q' L) (q : Move Q Q') :
    Move (glue P Q A B L) (glue P Q' A B L) := by
  apply Advance.move _ s.parts s'.parts (le_refl 1)
  exact s.advance s' (.refl _ 0) (q.advance s.right.parts) ⟨.refl _,by omega⟩

end
end Lax715214Proofs
