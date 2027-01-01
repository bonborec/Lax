import Lax715214Proofs.PlayMap

/-! Running a local play in the presence of stationary outside parts.
Final homogeneity suffices for the parts omitted from the test. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E F : Edges} {V W X Y Z U A B M D T : Vertices} {P Q L K R S : Family}
    {k i j : ℕ} {b c : Vertices → Vertices}

theorem Legal.restore (h : Legal E R k P) (w : Width E Q)
    (budget : ∀ X ∈ R, (redSet E Q X).card + k ≤ 2)
    (clear : ∀ X ∈ Q, X ∉ R → ∀ Y ∈ P, ¬ Red E X Y) : Width E (P ∪ Q) := by
  intro X x
  rcases mem_union.mp x with m|m
  · apply le_trans _ (h.mobile m)
    apply card_le_card
    intro Y y
    obtain ⟨z,n,r⟩ := mem_redSet.mp y
    refine mem_redSet.mpr ⟨?_,n,r⟩
    rcases mem_union.mp z with a|a
    · exact mem_union_left _ a
    exact mem_union_right _ (by_contra fun v => clear Y a v X m r.symm)
  by_cases a : X ∈ R
  · rw [union_comm]
    unfold redSet
    rw [filter_union]
    exact (card_union_le _ _).trans ((Nat.add_le_add_left (h.pins a) _).trans (budget _ a))
  apply le_trans _ (w m)
  apply card_le_card
  intro Y y
  obtain ⟨z,n,r⟩ := mem_redSet.mp y
  exact mem_redSet.mpr ⟨(mem_union.mp z).resolve_left (fun l => clear _ m a _ l r),n,r⟩

theorem Play.restore (z : Play E R k P L) (p : Parts V P) (q : Parts W Q) (d : Disjoint V W)
    (w : Width E Q) (budget : ∀ X ∈ R, (redSet E Q X).card + k ≤ 2)
    (clear : ∀ X ∈ Q, X ∉ R → ∀ Y ∈ L, ¬ Red E X Y) : Reach E (P ∪ Q) (L ∪ Q) := by
  apply Walk.reach
  apply z.wait p q d
  intro U _ r h
  apply h.restore w budget
  intro X x a Y y m
  obtain ⟨A,b,l⟩ := r y
  exact clear X x a A b (m.mono (Subset.refl _) l)

theorem Legal.add (h : Legal E R k P) (g : Legal E R i Q) (c : Clear E P Q) :
    Legal E R (k+i) (P ∪ Q) := by
  constructor
  · intro X x
    rcases mem_union.mp x with a|a
    · apply le_trans _ (h.mobile a)
      apply card_le_card
      intro Y y
      obtain ⟨z,n,r⟩ := mem_redSet.mp y
      exact mem_redSet.mpr ⟨(mem_union.mp z).imp_left
        (fun v => (mem_union.mp v).resolve_right (fun k => c a k r)) |> mem_union.mpr,n,r⟩
    apply le_trans _ (g.mobile a)
    apply card_le_card
    intro Y y
    obtain ⟨z,n,r⟩ := mem_redSet.mp y
    exact mem_redSet.mpr ⟨(mem_union.mp z).imp_left
      (fun v => (mem_union.mp v).resolve_left (fun k => c k a r.symm)) |> mem_union.mpr,n,r⟩
  intro X x
  unfold redSet
  rw [filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add (h.pins x) (g.pins x))

theorem Play.add (z : Play E R k P L) (p : Parts V P) (q : Parts W Q) (d : Disjoint V W)
    (g : Legal E R i Q) (c : Clear E L Q) :
    Play E R (k+i) (P ∪ Q) (L ∪ Q) :=
  z.wait p q d (fun _ r h => h.add g (c.refine r (.refl _)))

end
end Lax715214Proofs
