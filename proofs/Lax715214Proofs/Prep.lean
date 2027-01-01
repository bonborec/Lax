import Lax715214Proofs.Local

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B D T S : Vertices} {P Q L K R M : Family}
    {k i j : ℕ} {H : History E V}

theorem Parts.split_mobile (p : Parts V P) (l : M ⊆ P) (d : Disjoint D (flat M)) :
    restrict P (D ∪ flat M) = restrict P D ∪ M := by
  have aux {X} (x : X ∈ P) (n : X ∉ M) : X ∩ (D ∪ flat M) = X ∩ D := by
    ext v
    rw [mem_inter,mem_inter,mem_union]
    refine ⟨fun ⟨m,a⟩ => ⟨m,a.resolve_right ?_⟩,fun h => ⟨h.1,.inl h.2⟩⟩
    intro k
    obtain ⟨Y,y,s⟩ := mem_flat.mp k
    exact n (p.unique (l y) x s m ▸ y)
  have yes {X} (x : X ∈ M) : X ∩ (D ∪ flat M) = X :=
    inter_eq_left.mpr ((p.of_sub l).sub x |>.trans subset_union_right)
  ext X
  rw [mem_union]
  constructor
  · intro h
    obtain ⟨m,Y,y,rfl⟩ := mem_restrict.mp h
    by_cases b : Y ∈ M
    · exact .inr ((yes b).symm ▸ b)
    rw [aux y b] at m ⊢
    exact .inl (restrict_part y m)
  rintro (a|a)
  · obtain ⟨m,Y,y,rfl⟩ := mem_restrict.mp a
    obtain ⟨_,u⟩ := m
    have no : Y ∉ M := fun b => disjoint_right.mp d ((p.of_sub l).sub b (mem_inter.mp u).1)
      (mem_inter.mp u).2
    exact mem_restrict.mpr ⟨⟨_,u⟩,_,y,aux y no⟩
  exact mem_restrict.mpr ⟨p.ne (l a),_,l a,yes a⟩

theorem History.prepare (H : History E V) (dv : D ⊆ V)
    (clean : ∀ X ∈ H.part i, (D ∩ X).Nonempty → ∀ A ∈ R, ¬ Red E A X) :
    Play E R 0 (singles D) (restrict (H.part i) D) := by
  have z := (H.fromStart i).project (singles_parts _) D
  rw [restrict_singles dv] at z
  have c := clear_projection (H.width i) D clean
  apply z.walk.map (singles_parts _) id
  · exact fun _ _ m _ => m
  intro U _ _ w v
  apply legal_clear v
  intro X x A a r
  obtain ⟨Y,y,m⟩ := w x
  have b := c.pins a
  have ne : Y ≠ A := by
    intro e
    obtain ⟨g,Z,h,f⟩ := mem_restrict.mp y
    have k : (D ∩ Z).Nonempty := by rw [inter_comm,f];exact g
    apply clean _ h k A a
    exact r.symm.mono (Subset.refl _) (m.trans (f ▸ inter_subset_left))
  have mem := mem_redSet.mpr ⟨y,ne,r.symm.mono (Subset.refl _) m⟩
  exact (Nat.not_lt_of_le b) (card_pos.mpr ⟨_,mem⟩)

theorem prep_buffers (H : History E V) (dv : D ⊆ V) (l : M ⊆ H.part i)
    (d : Disjoint D (flat M)) (none : ∀ X ∈ M, ¬ Link E D X)
    (p : Play E R k (singles D) (restrict (H.part i) D))
    (m : Legal E R j M) :
    Play E R (k+j) (singles D ∪ M) (restrict (H.part i) (D ∪ flat M)) := by
  rw [(H.parts i).split_mobile l d]
  apply p.add (singles_parts _) ((H.parts i).of_sub l) d m
  intro X x Y y r
  exact none _ y (Link.mono (red_iff.mp r).2 (((H.parts i).project dv).sub x) (Subset.refl _))

end
end Lax715214Proofs
