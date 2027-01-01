import Lax715214Proofs.Masks
import Lax715214Proofs.Anchors

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def near (P : Family) (X : Vertices) : Family := P.filter fun T => (T ∩ X).Nonempty
def far (P : Family) (X : Vertices) : Family := P.filter fun T => Disjoint T X
def hidden (P : Family) (X A : Vertices) : Family := far (near P X) A
def piece (P : Family) (K : Vertices) : Vertices := flat (near P K)

/-- Every block that straddles the cut has an anchor inside. -/
structure Marked (P : Family) (X A : Vertices) : Prop where
  sub : A ⊆ X
  pure : ∀ {T}, T ∈ hidden P X A → T ⊆ X

variable {V X Y Z A B T U D K : Vertices} {P Q : Family} {x : ℕ} {E : Edges}
    {H : History E V}

@[simp] theorem mem_near : T ∈ near P X ↔ T ∈ P ∧ (T ∩ X).Nonempty := mem_filter
@[simp] theorem mem_far : T ∈ far P X ↔ T ∈ P ∧ Disjoint T X := mem_filter
@[simp] theorem mem_hidden :
    T ∈ hidden P X A ↔ T ∈ P ∧ (T ∩ X).Nonempty ∧ Disjoint T A := by
  simp [hidden,and_assoc]

theorem near_subset (P : Family) (X : Vertices) : near P X ⊆ P := filter_subset _ _
theorem far_subset (P : Family) (X : Vertices) : far P X ⊆ P := filter_subset _ _
theorem hidden_subset (P : Family) (X A : Vertices) : hidden P X A ⊆ P :=
  (far_subset _ _).trans (near_subset _ _)

theorem near_mono (P : Family) (xy : X ⊆ Y) : near P X ⊆ near P Y := by
  intro T h
  obtain ⟨t,k⟩ := mem_near.mp h
  exact mem_near.mpr ⟨t,k.mono (inter_subset_inter Subset.rfl xy)⟩

theorem near_or_far (t : T ∈ P) (X : Vertices) : T ∈ near P X ∨ T ∈ far P X := by
  by_cases h : Disjoint T X
  · exact .inr (mem_far.mpr ⟨t,h⟩)
  exact .inl (mem_near.mpr ⟨t,not_disjoint_iff_nonempty_inter.mp h⟩)

theorem near_not_far (h : T ∈ near P X) (k : T ∈ far P X) : False :=
  not_disjoint_iff_nonempty_inter.mpr (mem_near.mp h).2 (mem_far.mp k).2

theorem near_or_hidden (t : T ∈ near P X) (A : Vertices) : T ∈ near P A ∨ T ∈ hidden P X A := by
  rcases near_or_far (mem_near.mp t).1 A with m|f
  · exact .inl m
  exact .inr (mem_far.mpr ⟨t,(mem_far.mp f).2⟩)

theorem hidden_not_near (h : T ∈ hidden P X A) (k : T ∈ near P A) : False :=
  not_disjoint_iff_nonempty_inter.mpr (mem_near.mp k).2 (mem_hidden.mp h).2.2

theorem Parts.near_all (p : Parts V P) : near P V = P := by
  refine Subset.antisymm (near_subset _ _) fun T t => ?_
  exact mem_near.mpr ⟨t,by rw [inter_eq_left.mpr (p.sub t)]; exact p.ne t⟩

theorem Parts.far_empty (p : Parts V P) : far P V = ∅ := by
  ext T
  simp only [notMem_empty,iff_false]
  intro k
  exact near_not_far (p.near_all.symm ▸ (mem_far.mp k).1) k

theorem near_key (h : T ∈ near P A) : T ∩ A ∈ restrict P A :=
  restrict_part (mem_near.mp h).1 (mem_near.mp h).2

theorem key_near (h : K ∈ restrict P A) : ∃ T ∈ near P A, T ∩ A = K := by
  obtain ⟨k,T,t,rfl⟩ := mem_restrict.mp h
  exact ⟨T,mem_near.mpr ⟨t,k⟩,rfl⟩

theorem Parts.piece_eq (p : Parts V P) (t : T ∈ P) (k : K.Nonempty) (le : K ⊆ T) :
    piece P K = T := by
  ext x
  rw [piece,mem_flat]
  constructor
  · rintro ⟨U,u,xu⟩
    obtain ⟨m,y,hy⟩ := mem_near.mp u
    exact p.unique m t (mem_inter.mp hy).1 (le (mem_inter.mp hy).2) ▸ xu
  · exact fun h => ⟨T,mem_near.mpr ⟨t,by rw [inter_eq_right.mpr le];exact k⟩,h⟩

theorem Parts.piece_key (p : Parts V P) (t : T ∈ near P A) : piece P (T ∩ A) = T :=
  p.piece_eq (mem_near.mp t).1 (mem_near.mp t).2 inter_subset_left

theorem Parts.key_piece (p : Parts V P) (k : K ∈ restrict P A) :
    piece P K ∈ near P A ∧ piece P K ∩ A = K := by
  obtain ⟨T,t,rfl⟩ := key_near k
  rw [p.piece_key t]
  exact ⟨t,rfl⟩

theorem Parts.key_inj (p : Parts V P) (t : T ∈ near P A) (u : U ∈ near P A) :
    T ∩ A = U ∩ A ↔ T = U :=
  ⟨fun e => restriction_ancestor p (mem_near.mp t).1 (mem_near.mp u).1 (mem_near.mp t).2 e,
    fun e => e ▸ rfl⟩

theorem key_inter (T : Vertices) (ax : A ⊆ X) : T ∩ X ∩ A = T ∩ A := by
  rw [inter_assoc,inter_eq_right.mpr ax]

theorem key_project (ax : A ⊆ X) (h : T ∈ near P A) : T ∩ X ∈ near (restrict P X) A :=
  mem_near.mpr ⟨near_key (near_mono P ax h),by rw [key_inter T ax];exact (mem_near.mp h).2⟩

theorem marked_far (p : Parts V P) (h : T ∈ far P X) : T ⊆ V \ X := by
  obtain ⟨t,d⟩ := mem_far.mp h
  exact fun _ hx => mem_sdiff.mpr ⟨p.sub t hx,disjoint_left.mp d hx⟩

theorem Marked.hidden_eq (m : Marked P X A) : hidden P X A = far (restrict P X) A := by
  ext T
  constructor
  · intro h
    obtain ⟨t,k,d⟩ := mem_hidden.mp h
    exact mem_far.mpr ⟨mem_restrict.mpr ⟨k.mono inter_subset_left,T,t,inter_eq_left.mpr (m.pure h)⟩,d⟩
  intro h
  obtain ⟨t,d⟩ := mem_far.mp h
  obtain ⟨k,U,u,rfl⟩ := mem_restrict.mp t
  have n : Disjoint U A := disjoint_left.mpr fun _ hu ha =>
    disjoint_left.mp d (mem_inter.mpr ⟨hu,m.sub ha⟩) ha
  have g := mem_hidden.mpr ⟨u,k,n⟩
  rw [inter_eq_left.mpr (m.pure g)]
  exact g

theorem Anchors.marked (h : Anchors H X A) (i : ℕ) : Marked (H.part i) X A := by
  refine ⟨h.sub,?_⟩
  intro T w
  obtain ⟨t,k,d⟩ := mem_hidden.mp w
  by_contra n
  exact not_disjoint_iff_nonempty_inter.mpr (h.hit i _ t ⟨k,.inr (.inl n)⟩) d

theorem Anchors.clean (h : Anchors H X A) (i : ℕ)
    (w : T ∈ hidden (H.part i) X A) (f : U ∈ far (H.part i) X) : ¬ Red E T U := by
  obtain ⟨t,k,d⟩ := mem_hidden.mp w
  obtain ⟨u,l⟩ := mem_far.mp f
  intro e
  exact not_disjoint_iff_nonempty_inter.mpr
    (h.hit i _ t ⟨k,.inr (.inr ⟨_,u,l,e⟩)⟩) d

theorem Anchors.many (h : Anchors H X A) (i : ℕ) (u : (hidden (H.part i) X A).Nonempty) :
    12 < (restrict (H.part i) X).card := by
  obtain ⟨T,w⟩ := u
  obtain ⟨t,k,d⟩ := mem_hidden.mp w
  by_contra! l
  exact not_disjoint_iff_nonempty_inter.mpr (h.hit i _ t ⟨k,.inl l⟩) d

end
end Lax715214Proofs
