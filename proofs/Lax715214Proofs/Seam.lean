import Lax715214Proofs.Refinement

namespace Lax715214Proofs
open Finset Classical
noncomputable section

/-- K is the name of a joint block. Its portion in one child is
identified by restricting K to that child's anchors. -/
def portion (P : Family) (A K : Vertices) := piece P (K ∩ A)

def together (P Q : Family) (A B K : Vertices) :=
  portion P A K ∪ portion Q B K

def glue (P Q : Family) (A B : Vertices) (L : Family) :=
  far P A ∪ far Q B ∪ L.image (together P Q A B)

structure Aligned (X A : Vertices) (P L : Family) : Prop where
  parts : Parts X P
  sub : A ⊆ X
  keys : restrict P A = restrict L A

structure Seam (X Y A B : Vertices) (P Q L : Family) : Prop where
  dis : Disjoint X Y
  left : Aligned X A P L
  right : Aligned Y B Q L
  keys : Parts (A ∪ B) L

variable {V X Y A B K D T U : Vertices} {P Q L R : Family} {x : ℕ}

@[simp] theorem piece_empty (P : Family) : piece P ∅ = ∅ := by
  ext; simp [piece]

theorem Aligned.none (h : Disjoint K A) (P : Family) : portion P A K = ∅ := by
  rw [portion,disjoint_iff_inter_eq_empty.mp h,piece_empty]

theorem Aligned.has (s : Aligned X A P L) (k : K ∈ near L A) :
    portion P A K ∈ near P A ∧ portion P A K ∩ A = K ∩ A :=
  s.parts.key_piece (s.keys.symm ▸ near_key k)

theorem Aligned.support (s : Aligned X A P L) (k : K ∈ L) : portion P A K ⊆ X := by
  rcases near_or_far k A with n|f
  · exact s.parts.sub (mem_near.mp (s.has n).1).1
  rw [none (mem_far.mp f).2]
  exact empty_subset _

theorem Aligned.inter (s : Aligned X A P L) (k : K ∈ L) : portion P A K ∩ A = K ∩ A := by
  rcases near_or_far k A with n|f
  · exact (s.has n).2
  rw [none (mem_far.mp f).2,empty_inter,disjoint_iff_inter_eq_empty.mp (mem_far.mp f).2]

theorem Aligned.mem (s : Aligned X A P L) (k : K ∈ L) (h : x ∈ portion P A K) :
    K ∈ near L A ∧ portion P A K ∈ near P A := by
  rcases near_or_far k A with n|f
  · exact ⟨n,(s.has n).1⟩
  rw [none (mem_far.mp f).2] at h
  simp at h

theorem Aligned.rep (s : Aligned X A P L) (t : T ∈ near P A) :
    ∃ K ∈ near L A, portion P A K = T := by
  obtain ⟨K,k,e⟩ := key_near (s.keys ▸ near_key t : T ∩ A ∈ restrict L A)
  exact ⟨K,k,by rw [portion,e,s.parts.piece_key t]⟩

theorem Aligned.unique (s : Aligned X A P L) (l : Parts V L) (k : K ∈ L) (d : D ∈ L)
    (hx : x ∈ portion P A K) (hy : x ∈ portion P A D) : K = D := by
  obtain ⟨n,a⟩ := s.mem k hx
  obtain ⟨m,b⟩ := s.mem d hy
  have e := s.parts.unique (mem_near.mp a).1 (mem_near.mp b).1 hx hy
  exact (l.key_inj n m).mp (by rw [← s.inter k,← s.inter d,e])

theorem Aligned.far (s : Aligned X A P L) (k : K ∈ L) (t : T ∈ Lax715214Proofs.far P A)
    (hx : x ∈ portion P A K) (hy : x ∈ T) : False := by
  have n := (s.mem k hx).2
  have eq := s.parts.unique (mem_near.mp n).1 (mem_far.mp t).1 hx hy
  exact near_not_far (eq ▸ n) t

theorem Aligned.refines {P' L' : Family} (s : Aligned X A P L) (t : Aligned X A P' L')
    (r : Refines P P') (k : K ∈ L) (d : D ∈ L') (kd : K ⊆ D) :
    portion P A K ⊆ portion P' A D := by
  intro x hx
  obtain ⟨n,m⟩ := s.mem k hx
  obtain ⟨y,hy⟩ := (mem_near.mp n).2
  have z : y ∈ D ∩ A := inter_subset_inter kd Subset.rfl hy
  have nd := mem_near.mpr ⟨d,y,z⟩
  exact r.to t.parts (mem_near.mp m).1 (mem_near.mp (t.has nd).1).1
    (mem_inter.mp ((s.inter k).symm ▸ hy : y ∈ portion P A K ∩ A)).1
    (mem_inter.mp ((t.inter d).symm ▸ z : y ∈ portion P' A D ∩ A)).1 hx

theorem together_comm (P Q : Family) (A B K : Vertices) :
    together P Q A B K = together Q P B A K := union_comm _ _

theorem glue_comm (P Q : Family) (A B : Vertices) (L : Family) :
    glue P Q A B L = glue Q P B A L := by
  rw [glue,glue,union_comm (far P A),show together P Q A B = together Q P B A from
    funext (together_comm P Q A B)]

theorem mem_glue : T ∈ glue P Q A B L ↔
    T ∈ far P A ∨ T ∈ far Q B ∨ ∃ K ∈ L, together P Q A B K = T := by
  simp [glue]

namespace Seam
variable (s : Seam X Y A B P Q L)
include s

theorem swap : Seam Y X B A Q P L :=
  ⟨s.dis.symm,s.right,s.left,by rw [union_comm];exact s.keys⟩

theorem left_piece (k : K ∈ L) : together P Q A B K ∩ X = portion P A K := by
  rw [together,union_inter_distrib_right,inter_eq_left.mpr (s.left.support k),
    disjoint_iff_inter_eq_empty.mp (s.dis.symm.mono_left (s.right.support k)),union_empty]

theorem left_key (k : K ∈ L) : together P Q A B K ∩ A = K ∩ A := by
  rw [← key_inter _ s.left.sub,s.left_piece k,s.left.inter k]

theorem key (k : K ∈ L) : together P Q A B K ∩ (A ∪ B) = K := by
  rw [inter_union_distrib_left,s.left_key k,together_comm,s.swap.left_key k,
    ← inter_union_distrib_left,inter_eq_left.mpr (s.keys.sub k)]

theorem left_cover (hx : x ∈ X) : ∃ T ∈ glue P Q A B L, x ∈ T := by
  obtain ⟨U,u,xu⟩ := s.left.parts.cover hx
  rcases near_or_far u A with n|f
  · obtain ⟨K,k,rfl⟩ := s.left.rep n
    exact ⟨_,mem_glue.mpr (.inr (.inr ⟨_,(mem_near.mp k).1,rfl⟩)),mem_union_left _ xu⟩
  exact ⟨_,mem_glue.mpr (.inl f),xu⟩

theorem cases_left (t : T ∈ glue P Q A B L) (hx : x ∈ X) (xt : x ∈ T) :
    T ∈ far P A ∨ ∃ K ∈ L, together P Q A B K = T ∧ x ∈ portion P A K := by
  rcases mem_glue.mp t with a|b|⟨K,k,rfl⟩
  · exact .inl a
  · exact False.elim (disjoint_left.mp s.dis hx (s.right.parts.sub (mem_far.mp b).1 xt))
  exact .inr ⟨K,k,rfl,(s.left_piece k) ▸ mem_inter.mpr ⟨xt,hx⟩⟩

theorem left_unique (t : T ∈ glue P Q A B L) (u : U ∈ glue P Q A B L)
    (hx : x ∈ X) (xt : x ∈ T) (xu : x ∈ U) : T = U := by
  rcases s.cases_left t hx xt with a|⟨K,k,rfl,xk⟩ <;>
    rcases s.cases_left u hx xu with b|⟨D,d,rfl,xd⟩
  · exact s.left.parts.unique (mem_far.mp a).1 (mem_far.mp b).1 xt xu
  · exact False.elim (s.left.far d a xd xt)
  · exact False.elim (s.left.far k b xk xu)
  rw [s.left.unique s.keys k d xk xd]

theorem parts : Parts (X ∪ Y) (glue P Q A B L) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro T t
    rcases mem_glue.mp t with a|b|⟨K,k,rfl⟩
    · exact s.left.parts.ne (mem_far.mp a).1
    · exact s.right.parts.ne (mem_far.mp b).1
    exact (s.keys.ne k).mono ((s.key k).symm.subset.trans inter_subset_left)
  · intro T t
    rcases mem_glue.mp t with a|b|⟨K,k,rfl⟩
    · exact (s.left.parts.sub (mem_far.mp a).1).trans subset_union_left
    · exact (s.right.parts.sub (mem_far.mp b).1).trans subset_union_right
    exact union_subset_union (s.left.support k) (s.right.support k)
  · intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact s.left_cover hx
    rw [glue_comm];exact s.swap.left_cover hx
  · intro T U t u x xt xu
    rcases mem_union.mp (show x ∈ X ∪ Y from by
      rcases mem_glue.mp t with a|b|⟨K,k,rfl⟩
      · exact mem_union_left _ (s.left.parts.sub (mem_far.mp a).1 xt)
      · exact mem_union_right _ (s.right.parts.sub (mem_far.mp b).1 xt)
      exact union_subset_union (s.left.support k) (s.right.support k) xt) with a|b
    · exact s.left_unique t u a xt xu
    rw [glue_comm] at t u
    exact s.swap.left_unique t u b xt xu

end Seam
end
end Lax715214Proofs
