import Lax715214Proofs.Combine

/-! Reconstruction in the other direction. An exterior part of a child
is outside the parent, hidden in the sibling, or named at the parent. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

def attachment (E : Edges) (V X B : Vertices) (g h : Frame) (K : Vertices) :=
  mask E (V \ X) X (g.inside (K ∩ B) ∪ h.outside K)

def remainder (E : Edges) (V X A B : Vertices) (g h : Frame) :=
  mask E (V \ X) X (h.away ∪ g.dust) ∪
    (far h.keys A).biUnion (attachment E V X B g h)

def Expectations (E : Edges) (V X A B : Vertices) (f g h : Frame) :=
  f.outside ∅ = ∅ ∧ f.away = remainder E V X A B g h ∧
  ∀ K ∈ near h.keys A, f.outside (K ∩ A) = attachment E V X B g h K

def Apart (E : Edges) (V X A B : Vertices) (f g h : Frame) :=
  ∀ K ∈ far h.keys A, ∀ x ∈ f.dust, ¬ Red E {x} (attachment E V X B g h K)

theorem split_diff (d : Disjoint X Y) (T : Vertices) :
    (T ∩ Y) ∪ (T \ (X ∪ Y)) = T \ X := by
  ext x
  have := fun (a : x ∈ X) (b : x ∈ Y) => disjoint_left.mp d a b
  simp only [mem_union,mem_inter,mem_sdiff]
  tauto

theorem near_inter (K T : Vertices) (ab : A ⊆ B) (e : T ∩ B = K) :
    (K ∩ A).Nonempty ↔ (T ∩ A).Nonempty := by
  rw [← e,key_inter T ab]

namespace Joint
variable (s : Joint E L V V X Y A B Q f g h)
    (out : Outside E V (X ∪ Y) Q h)
include s

theorem key_of_left (k : K ∈ near h.keys A) :
    piece Q (K ∩ A) = piece Q K := by
  obtain ⟨l,n⟩ := mem_near.mp k
  obtain ⟨t,a⟩ := s.parts.key_piece (s.keys ▸ l : K ∈ restrict Q (A ∪ B))
  exact s.parts.piece_eq (mem_near.mp t).1 n
    (inter_subset_left.trans (a.symm.subset.trans inter_subset_left))

theorem far_key (k : K ∈ far h.keys A) : piece Q K ∈ far Q X := by
  obtain ⟨l,d⟩ := mem_far.mp k
  obtain ⟨t,a⟩ := s.parts.key_piece (s.keys ▸ l : K ∈ restrict Q (A ∪ B))
  have u := (mem_near.mp t).1
  apply mem_far.mpr
  refine ⟨u,?_⟩
  by_contra n
  have m := (s.left.meets (s.dis.mono_right s.right.sub) t).mpr
    (not_disjoint_iff_nonempty_inter.mp n)
  exact not_disjoint_iff_nonempty_inter.mpr
    ((near_inter _ _ subset_union_left a).mpr (mem_near.mp m).2) d

theorem far_rep (t : T ∈ far Q X) (u : T ∈ near Q (A ∪ B)) :
    T ∩ (A ∪ B) ∈ far h.keys A :=
  mem_far.mpr ⟨s.keys.symm ▸ near_key u,((mem_far.mp t).2.mono_right s.left.sub).mono_left
    inter_subset_left⟩

theorem far_flat :
    flat (far Q X) = (flat (far Q (X ∪ Y)) ∪ flat (hidden Q Y B)) ∪
      (far h.keys A).biUnion (fun K => piece Q K \ X) := by
  ext x
  simp only [mem_union,mem_flat,mem_biUnion]
  constructor
  · rintro ⟨T,t,xt⟩
    rcases near_or_far (mem_far.mp t).1 (X ∪ Y) with n|a
    · rcases near_or_hidden n (A ∪ B) with u|b
      · exact .inr ⟨_,s.far_rep t u,by
          rw [s.parts.piece_key u]
          exact mem_sdiff.mpr ⟨xt,disjoint_left.mp (mem_far.mp t).2 xt⟩⟩
      rw [s.left.hidden_union s.right s.dis] at b
      rcases mem_union.mp b with z|z
      · exact False.elim (near_not_far (mem_far.mp z).1 t)
      exact .inl (.inr ⟨_,z,xt⟩)
    exact .inl (.inl ⟨_,a,xt⟩)
  · rintro ((⟨T,t,xt⟩|⟨T,t,xt⟩)|⟨K,k,xk⟩)
    · obtain ⟨u,d⟩ := mem_far.mp t
      exact ⟨T,mem_far.mpr ⟨u,d.mono_right subset_union_left⟩,xt⟩
    · exact ⟨T,s.right.hidden_far s.dis.symm t,xt⟩
    exact ⟨_,s.far_key k,(mem_sdiff.mp xk).1⟩

include out

theorem attached (k : K ∈ h.addr) :
    attachment E V X B g h K = mask E (V \ X) X (piece Q K \ X) := by
  have l := piece_sub s.parts s.keys k
  rw [attachment,s.swap.inside k,out.outer K k,
    mask_fold_union E _ inter_subset_right (diff_sub s.xv s.dis)
      (sdiff_subset_sdiff l Subset.rfl) subset_union_left,split_diff s.dis]

theorem free : remainder E V X A B g h = mask E (V \ X) X (flat (far Q X)) := by
  rw [remainder,out.away,s.second.dust,
    mask_fold_union E _ (flat_far s.parts _) subset_union_left s.right.flat (diff_sub s.xv s.dis),
    s.far_flat,mask_union E _ _ (_ ∪ _),mask_biUnion]
  congr 1
  apply biUnion_congr rfl
  intro K k
  exact s.attached out (addr_of_key (mem_far.mp k).1)

theorem expectations : Expectations E V X A B f g h ↔ Outside E V X Q f := by
  constructor
  · rintro ⟨z,u,hf⟩
    refine ⟨fun K k => ?_,u.trans (s.free out)⟩
    rcases mem_insert.mp k with rfl|a
    · simp [z]
    have m : K ∈ restrict h.keys A := by
      rw [s.keys,restrict_restrict _ subset_union_left,← s.first.keys]
      exact a
    obtain ⟨D,d,rfl⟩ := key_near m
    rw [hf _ d,s.key_of_left d,s.attached out (addr_of_key (mem_near.mp d).1)]
  intro a
  refine ⟨by rw [a.outer _ (addr_empty _)];simp,a.away.trans (s.free out).symm,?_⟩
  intro K k
  have m := addr_of_key (mem_near.mp k).1
  rw [s.attached out m,a.outer _ (s.addr m),s.key_of_left k]

end Joint
end
end Lax715214Proofs
