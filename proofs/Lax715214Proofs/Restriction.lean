import Lax715214Proofs.Parts

namespace Lax715214Proofs
open Finset
variable {V X Y Z A B D T : Vertices} {P Q R : Family} {x y : ℕ}

theorem mem_restrict : T ∈ restrict P X ↔ T.Nonempty ∧ ∃ A ∈ P, A ∩ X = T := by
  simp [restrict,Finset.nonempty_iff_ne_empty]

theorem restrict_part (a : A ∈ P) (h : (A ∩ X).Nonempty) : A ∩ X ∈ restrict P X :=
  mem_restrict.mpr ⟨h,A,a,rfl⟩

theorem Parts.project (p : Parts V P) (h : X ⊆ V) : Parts X (restrict P X) := by
  refine ⟨fun a => (mem_restrict.mp a).1,?_,?_,?_⟩
  · intro T t
    obtain ⟨_,A,_,rfl⟩ := mem_restrict.mp t
    exact inter_subset_right
  · intro x hx
    obtain ⟨A,a,l⟩ := p.cover (h hx)
    have k := mem_inter.mpr ⟨l,hx⟩
    exact ⟨_,restrict_part a ⟨x,k⟩,k⟩
  · intro T D t d v hv hw
    obtain ⟨_,A,a,rfl⟩ := mem_restrict.mp t
    obtain ⟨_,B,b,rfl⟩ := mem_restrict.mp d
    rw [p.unique a b (mem_inter.mp hv).1 (mem_inter.mp hw).1]

theorem Parts.restrict_eq (p : Parts V P) (h : X ⊆ V) (xv : x ∈ X) :
    block (restrict P X) x = block P x ∩ X := by
  have a := mem_inter.mpr ⟨p.mem (h xv),xv⟩
  exact (p.project h).block_eq (restrict_part (p.has (h xv)) ⟨_,a⟩) a

theorem Parts.restrict_self (p : Parts V P) : restrict P V = P :=
  (p.project (Subset.refl _)).ext p fun _ hx =>
    (p.restrict_eq (Subset.refl _) hx).trans (inter_eq_left.mpr (p.sub (p.has hx)))

theorem restrict_singles (h : X ⊆ V) : restrict (singles V) X = singles X := by
  apply ((singles_parts V).project h).ext (singles_parts X)
  intro x hx
  rw [(singles_parts V).restrict_eq h hx,block_singles hx,block_singles (h hx),
    inter_eq_left.mpr (singleton_subset_iff.mpr hx)]

theorem restrict_restrict (P : Family) (h : X ⊆ Y) :
    restrict (restrict P Y) X = restrict P X := by
  ext T
  simp only [mem_restrict]
  constructor
  · rintro ⟨ht,A,⟨_,B,b,rfl⟩,rfl⟩
    exact ⟨ht,B,b,by rw [inter_assoc,inter_eq_right.mpr h]⟩
  · rintro ⟨ht,A,a,rfl⟩
    exact ⟨ht,A ∩ Y,⟨ht.mono (inter_subset_inter (Subset.refl _) h),A,a,rfl⟩,
      by rw [inter_assoc,inter_eq_right.mpr h]⟩

theorem restriction_ancestor (p : Parts V P) (a : A ∈ P) (b : B ∈ P)
    (h : (A ∩ X).Nonempty) (eq : A ∩ X = B ∩ X) : A = B := by
  obtain ⟨x,hx⟩ := h
  exact p.unique a b (mem_inter.mp hx).1 (mem_inter.mp (eq ▸ hx : x ∈ B ∩ X)).1

theorem restrict_card_le (P : Family) (X : Vertices) : (restrict P X).card ≤ P.card :=
  (card_erase_le).trans card_image_le

theorem restrict_merge_miss (P : Family) (B : Vertices) (h : ¬(A ∩ X).Nonempty) :
    restrict (merge P A B) X = restrict P X ∨ B ∉ P := by
  by_cases b : B ∈ P
  · left
    have e : (A ∪ B) ∩ X = B ∩ X := by rw [union_inter_distrib_right,not_nonempty_iff_eq_empty.mp h,empty_union]
    ext T
    simp only [mem_restrict,mem_merge]
    constructor
    · rintro ⟨ht,D,d,rfl⟩
      rcases d with rfl|⟨d,_⟩
      · exact ⟨ht,B,b,e.symm⟩
      · exact ⟨ht,D,d,rfl⟩
    · rintro ⟨ht,D,d,rfl⟩
      by_cases db : D = B
      · subst D
        exact ⟨ht,_,.inl rfl,e⟩
      exact ⟨ht,D,.inr ⟨d,fun da => h (da ▸ ht),db⟩,rfl⟩
  · exact .inr b

theorem restrict_merge_hit (p : Parts V P) (a : A ∈ P) (b : B ∈ P)
    (ha : (A ∩ X).Nonempty) (_hb : (B ∩ X).Nonempty) :
    restrict (merge P A B) X = merge (restrict P X) (A ∩ X) (B ∩ X) := by
  ext T
  simp only [mem_merge,mem_restrict]
  constructor
  · rintro ⟨ht,D,d,rfl⟩
    rcases d with rfl|⟨d,da,db⟩
    · exact .inl (union_inter_distrib_right _ _ _)
    · exact .inr ⟨⟨ht,D,d,rfl⟩,fun e => da (restriction_ancestor p d a ht e),
        fun e => db (restriction_ancestor p d b ht e)⟩
  · rintro (rfl|⟨⟨ht,D,d,rfl⟩,da,db⟩)
    · exact ⟨ha.mono subset_union_left,_,.inl rfl,union_inter_distrib_right _ _ _⟩
    · exact ⟨ht,D,.inr ⟨d,fun e => da (e ▸ rfl),fun e => db (e ▸ rfl)⟩,rfl⟩

theorem Join.restrict (j : Join P Q) (p : Parts V P) (X : Vertices) :
    Move (restrict P X) (restrict Q X) := by
  obtain ⟨A,a,B,b,ne,rfl⟩ := j
  by_cases ha : (A ∩ X).Nonempty
  · by_cases hb : (B ∩ X).Nonempty
    · exact .inr ⟨_,restrict_part a ha,_,restrict_part b hb,
        fun e => ne (restriction_ancestor p a b ha e),restrict_merge_hit p a b ha hb⟩
    · rw [merge_comm]
      exact .inl ((restrict_merge_miss P A hb).resolve_right (not_not.mpr a)).symm
  · exact .inl ((restrict_merge_miss P B ha).resolve_right (not_not.mpr b)).symm

theorem Move.restrict (j : Move P Q) (p : Parts V P) (X : Vertices) :
    Move (restrict P X) (restrict Q X) := by
  rcases j with rfl|j
  · exact .inl rfl
  · exact j.restrict p X

theorem Refines.restrict (r : Refines P Q) (X : Vertices) :
    Refines (restrict P X) (restrict Q X) := by
  intro T t
  obtain ⟨ne,A,a,rfl⟩ := mem_restrict.mp t
  obtain ⟨B,b,le⟩ := r a
  have s := inter_subset_inter le (Subset.refl X)
  exact ⟨_,restrict_part b (ne.mono s),s⟩

end Lax715214Proofs
