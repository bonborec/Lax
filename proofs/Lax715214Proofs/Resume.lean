import Lax715214Proofs.PairPlay

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

theorem Width.smaller (w : Width E P) (l : Q ⊆ P) : Width E Q :=
  fun _ x => (card_le_card (filter_subset_filter _ l)).trans (w (l x))

theorem resume_play {N R : Family} {g : Vertices → Vertices}
    (p : Parts V P) (d : Disjoint V T) (w : Width E P) (m : M ⊆ P)
    (wait : Reach E (singles (V ∪ T)) (P ∪ singles T)) (tail : Finish E P)
    (z : Play E R k (singles T ∪ M) N)
    (b : Bij M N g) (sub : ∀ X ∈ M, X ⊆ g X)
    (fit : ∀ X ∈ M, ∀ Y ∈ P \ M, color E Y (g X) ⊆ color E Y X)
    (edge : ∀ X ∈ M, ∀ Y ∈ M, X ≠ Y → Red E X Y)
    (budget : ∀ X ∈ R, (redSet E (P \ M) X).card + k ≤ 2)
    (clear : ∀ X ∈ P \ M, X ∉ R → ∀ Y ∈ M, ¬ Red E X Y) : Accept E (V ∪ T) := by
  have pm := (singles_parts T).union (p.of_sub m) (d.symm.mono_right (flat_sub p m))
  have side : P \ M ⊆ P := sdiff_subset
  have sep := disjoint_union_left.mpr
    ⟨d.symm.mono_right (flat_sub p side),p.flat_disj m side disjoint_sdiff_self_right⟩
  have run := z.restore pm (p.of_sub side) sep (w.smaller side) budget (by
    intro X x n Y y r
    obtain ⟨A,a,rfl⟩ := b.onto y
    have l := fit A a X x
    exact clear X x n A a ⟨l r.1,l r.2⟩)
  rw [union_assoc,union_sdiff_of_subset m,union_comm (singles T)] at run
  have reach := wait.trans run
  have q := reach.parts (singles_parts _)
  let f := fun X => if X ∈ M then g X else X
  have inF (X) (x : X ∈ P) : f X ∈ N ∪ (P \ M) := by
    unfold f
    split
    · exact mem_union_left _ (b.mem ‹_›)
    exact mem_union_right _ (mem_sdiff.mpr ⟨x,‹_›⟩)
  have extend (X) : X ⊆ f X := by
    unfold f
    split
    · exact sub _ ‹_›
    exact Subset.refl _
  have sim : Simulates E E P (N ∪ (P \ M)) f := by
    refine ⟨⟨fun _ => inF _,?_,?_⟩,?_⟩
    · intro X Y x y e
      by_contra n
      by_cases a : X ∈ M
      · by_cases c : Y ∈ M
        · exact n (b.inj a c (by simpa [f,a,c] using e))
        have v : g X = Y := by simpa [f,a,c] using e
        obtain ⟨_,u⟩ := p.ne x
        exact n (p.unique x y u (v ▸ sub X a u))
      have v : X = f Y := (if_neg a : f X = X).symm.trans e
      obtain ⟨_,u⟩ := p.ne y
      exact n (p.unique x y (v.symm ▸ extend Y u) u)
    · intro X x
      rcases mem_union.mp x with a|a
      · obtain ⟨Y,y,rfl⟩ := b.onto a
        exact ⟨_,m y,if_pos y⟩
      exact ⟨_,side a,if_neg (mem_sdiff.mp a).2⟩
    intro X x Y y n
    unfold f
    split_ifs with a c c
    · rw [(edge _ a _ c n).full]
      exact color_sub _ _ _
    · rw [color_comm,color_comm E X Y]
      exact fit _ a _ (mem_sdiff.mpr ⟨y,c⟩)
    · exact fit _ c _ (mem_sdiff.mpr ⟨x,a⟩)
    exact Subset.refl _
  obtain ⟨_,r,l⟩ := sim.finish p q tail
  exact ⟨_,reach.trans r,l⟩

end
end Lax715214Proofs
