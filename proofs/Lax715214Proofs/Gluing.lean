import Lax715214Proofs.Seam

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {V X Y A B T U K : Vertices} {P Q L R : Family}

namespace Seam
variable (s : Seam X Y A B P Q L)
include s

theorem marked : Marked (glue P Q A B L) X A := by
  refine ⟨s.left.sub,?_⟩
  intro T t
  obtain ⟨m,⟨x,hx⟩,d⟩ := mem_hidden.mp t
  obtain ⟨xt,xx⟩ := mem_inter.mp hx
  rcases s.cases_left m xx xt with f|⟨K,k,rfl,xk⟩
  · exact s.left.parts.sub (mem_far.mp f).1
  have n := (s.left.mem k xk).1
  exact False.elim (not_disjoint_iff_nonempty_inter.mpr
    (by rw [s.left_key k];exact (mem_near.mp n).2) d)

theorem project : restrict (glue P Q A B L) X = P := by
  ext T
  constructor
  · intro t
    obtain ⟨⟨x,hx⟩,U,u,rfl⟩ := mem_restrict.mp t
    obtain ⟨xt,xx⟩ := mem_inter.mp hx
    rcases s.cases_left u xx xt with f|⟨K,k,rfl,xk⟩
    · have h := (mem_far.mp f).1
      rwa [inter_eq_left.mpr (s.left.parts.sub h)]
    rw [s.left_piece k]
    exact (mem_near.mp (s.left.mem k xk).2).1
  intro t
  rcases near_or_far t A with n|f
  · obtain ⟨K,k,rfl⟩ := s.left.rep n
    have d := (mem_near.mp k).1
    exact mem_restrict.mpr ⟨s.left.parts.ne t,_,mem_glue.mpr (.inr (.inr ⟨K,d,rfl⟩)),s.left_piece d⟩
  exact mem_restrict.mpr ⟨s.left.parts.ne t,T,mem_glue.mpr (.inl f),
    inter_eq_left.mpr (s.left.parts.sub t)⟩

theorem project_right : restrict (glue P Q A B L) Y = Q := by
  rw [glue_comm,s.swap.project]

theorem restrict_keys : restrict (glue P Q A B L) (A ∪ B) = L := by
  ext K
  constructor
  · intro h
    obtain ⟨ne,T,t,rfl⟩ := mem_restrict.mp h
    rcases mem_glue.mp t with a|b|⟨D,d,rfl⟩
    · have dis := (s.dis.mono (s.left.parts.sub (mem_far.mp a).1) s.right.sub)
      exact False.elim (not_disjoint_iff_nonempty_inter.mpr ne
        (disjoint_union_right.mpr ⟨(mem_far.mp a).2,dis⟩))
    · have dis := (s.dis.symm.mono (s.right.parts.sub (mem_far.mp b).1) s.left.sub)
      exact False.elim (not_disjoint_iff_nonempty_inter.mpr ne
        (disjoint_union_right.mpr ⟨dis,(mem_far.mp b).2⟩))
    rwa [s.key d]
  intro k
  exact mem_restrict.mpr ⟨s.keys.ne k,_,mem_glue.mpr (.inr (.inr ⟨_,k,rfl⟩)),s.key k⟩

theorem marked_right : Marked (glue P Q A B L) Y B := by rw [glue_comm];exact s.swap.marked

omit s in
theorem refine_left {P' Q' L' : Family} (s' : Seam X Y A B P' Q' L')
    (p : Refines P P') (h : T ∈ P) : ∃ U ∈ glue P' Q' A B L', T ⊆ U := by
  obtain ⟨D,d,l⟩ := p h
  rcases near_or_far d A with a|f
  · obtain ⟨K,k,rfl⟩ := s'.left.rep a
    exact ⟨_,mem_glue.mpr (.inr (.inr ⟨K,(mem_near.mp k).1,rfl⟩)),l.trans subset_union_left⟩
  exact ⟨_,mem_glue.mpr (.inl f),l⟩

theorem refines {P' Q' L' : Family} (s' : Seam X Y A B P' Q' L')
    (p : Refines P P') (q : Refines Q Q') (l : Refines L L') :
    Refines (glue P Q A B L) (glue P' Q' A B L') := by
  intro T t
  rcases mem_glue.mp t with a|b|⟨K,k,rfl⟩
  · exact refine_left s' p (mem_far.mp a).1
  · rw [glue_comm]
    exact refine_left s'.swap q (mem_far.mp b).1
  obtain ⟨D,d,kd⟩ := l k
  exact ⟨_,mem_glue.mpr (.inr (.inr ⟨D,d,rfl⟩)),union_subset_union
    (s.left.refines s'.left p k d kd) (s.right.refines s'.right q k d kd)⟩

end Seam

theorem Marked.globalize (m : Marked R Y B) (k : Marked (restrict R Y) X A)
    (xy : X ⊆ Y) (sep : B ∩ X ⊆ A) :
    Marked R X A := by
  refine ⟨k.sub,?_⟩
  intro T h
  obtain ⟨t,z,d⟩ := mem_hidden.mp h
  have g : T ∩ Y ∈ hidden (restrict R Y) X A :=
    mem_hidden.mpr ⟨restrict_part t (z.mono (inter_subset_inter Subset.rfl xy)),
      by rwa [key_inter T xy],d.mono_left inter_subset_left⟩
  have tb : Disjoint T B := by
    refine disjoint_left.mpr fun x hx hb => ?_
    exact disjoint_left.mp d hx (sep (mem_inter.mpr ⟨hb,k.pure g (mem_inter.mpr ⟨hx,m.sub hb⟩)⟩))
  have ty := m.pure (mem_hidden.mpr ⟨t,z.mono (inter_subset_inter Subset.rfl xy),tb⟩)
  exact (inter_eq_left.mpr ty) ▸ k.pure g

theorem Marked.down (m : Marked R (X ∪ Y) (A ∪ B))
    (k : Marked (restrict R (X ∪ Y)) X A) (d : Disjoint X Y) (b : B ⊆ Y) :
    Marked R X A := by
  apply m.globalize k subset_union_left
  · intro x hx
    obtain ⟨u,xx⟩ := mem_inter.mp hx
    exact (mem_union.mp u).resolve_right (fun xb => disjoint_left.mp d xx (b xb))

theorem marked_seam (p : Parts V R) (sub : X ∪ Y ⊆ V) (d : Disjoint X Y)
    (a : A ⊆ X) (b : B ⊆ Y) :
    Seam X Y A B (restrict R X) (restrict R Y) (restrict R (A ∪ B)) :=
  ⟨d,⟨p.project (subset_union_left.trans sub),a,by
    rw [restrict_restrict _ a,restrict_restrict _ subset_union_left]⟩,
  ⟨p.project (subset_union_right.trans sub),b,by
    rw [restrict_restrict _ b,restrict_restrict _ subset_union_right]⟩,
  p.project ((union_subset_union a b).trans sub)⟩

theorem marked_portion (p : Parts V R) (xv : X ⊆ V) (m : Marked R X A) (d : Disjoint X B) (t : T ∈ near R (A ∪ B)) :
    portion (restrict R X) A (T ∩ (A ∪ B)) = T ∩ X := by
  rw [portion,key_inter _ subset_union_left]
  rcases near_or_far (mem_near.mp t).1 X with n|f
  · rcases near_or_hidden n A with a|h
    · have z := (p.project xv).piece_key (key_project m.sub a)
      rwa [key_inter T m.sub] at z
    have tx := m.pure h
    have ab := (mem_near.mp t).2
    obtain ⟨x,hx⟩ := ab
    obtain ⟨xt,hx⟩ := mem_inter.mp hx
    have xb := (mem_union.mp hx).resolve_left (disjoint_left.mp (mem_hidden.mp h).2.2 xt)
    exact False.elim (disjoint_left.mp d (tx xt) xb)
  rw [disjoint_iff_inter_eq_empty.mp (mem_far.mp f).2,
    disjoint_iff_inter_eq_empty.mp ((mem_far.mp f).2.mono_right m.sub),piece_empty]

end
end Lax715214Proofs
