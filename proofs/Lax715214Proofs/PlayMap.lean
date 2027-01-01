import Lax715214Proofs.Play

namespace Lax715214Proofs
open Finset Classical
noncomputable section

/-- A comparison of the mobile and pin rows, ignoring the rectangles
between stationary parts. -/
structure Compares (E F : Edges) (P Q R S : Family) (b c : Vertices → Vertices) : Prop where
  mobile : Simulates E F P Q b
  pins : Bij R S c
  rows : ∀ ⦃X⦄, X ∈ P → ∀ ⦃Y⦄, Y ∈ R → color F (b X) (c Y) ⊆ color E X Y

variable {E F : Edges} {V W X Y Z U A B M D T : Vertices} {P Q L K R S : Family}
    {k i j : ℕ} {b c : Vertices → Vertices}

theorem red_union_card (d : Disjoint P Q) (E : Edges) (X : Vertices) :
    (redSet E (P ∪ Q) X).card = (redSet E P X).card + (redSet E Q X).card := by
  unfold redSet
  rw [filter_union,card_union_of_disjoint (d.mono (filter_subset _ _) (filter_subset _ _))]

theorem red_weak {b : Vertices → Vertices} (s : Bij P Q b)
    (r : ∀ A ∈ P, b A ≠ Y → Red F Y (b A) → A ≠ X ∧ Red E X A) :
    (redSet F Q Y).card ≤ (redSet E P X).card := by
  apply card_le_card_of_surjOn b
  intro B h
  obtain ⟨m,n,k⟩ := mem_redSet.mp h
  obtain ⟨A,a,rfl⟩ := s.onto m
  exact ⟨A,mem_redSet.mpr ⟨a,r _ a n k⟩,rfl⟩

namespace Compares

variable (h : Compares E F P Q R S b c)
include h

theorem legal (dis : Disjoint P R) (z : Legal E R k P) : Legal F S k Q := by
  constructor
  · intro X m
    obtain ⟨A,a,rfl⟩ := h.mobile.bij.onto m
    have old := z.mobile a
    rw [red_union_card dis] at old
    refine le_trans ?_ old
    unfold redSet
    rw [filter_union]
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · apply red_weak h.mobile.bij
      intro U u n r
      have ne : U ≠ A := fun e => n (congrArg b e)
      have v := h.mobile.sub a u ne.symm
      exact ⟨ne,v r.1,v r.2⟩
    apply red_weak h.pins
    intro U u _ r
    have v := h.rows a u
    exact ⟨fun e => disjoint_left.mp dis a (e ▸ u),v r.1,v r.2⟩
  intro X m
  obtain ⟨A,a,rfl⟩ := h.pins.onto m
  apply le_trans _ (z.pins a)
  apply red_weak h.mobile.bij
  intro U u _ r
  have v := h.rows u a
  exact ⟨fun e => disjoint_left.mp dis u (e.symm ▸ a),Red.symm ⟨v r.symm.1,v r.symm.2⟩⟩

theorem coarsen (p : Parts V P) (q : Parts W Q) (l : Parts V L) (u : Refines P L) :
    Compares E F L (exchange P b L) R S (spread P b) c := by
  refine ⟨h.mobile.coarsen p q l u,h.pins,?_⟩
  intro X x Y y i m
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_color.mp m
  obtain ⟨A,a,k,g⟩ := (spread_mem p l u x).mp hv
  exact color_mono E k (Subset.refl _) (h.rows a y (ink_mem F g hw))

theorem play (p : Parts V P) (q : Parts W Q) (dis : ∀ X ∈ R, ¬ X ⊆ V) (z : Play E R k P L) :
    Play F S k Q (exchange P b L) := by
  rw [← exchange_self p h.mobile.bij]
  apply z.map p (exchange P b)
  · exact fun a r m _ => exchange_move p q h.mobile.bij a r m
  intro U u r _ v
  exact (h.coarsen p q u r).legal
    (disjoint_left.mpr fun _ a d => dis _ d (u.sub a)) v

end Compares
end
end Lax715214Proofs
