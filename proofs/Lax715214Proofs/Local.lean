import Lax715214Proofs.Relocate

/-! Local plays obtained by projecting a history. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B D T S : Vertices} {P Q L K R M : Family}
    {k i j : ℕ} {H : History E V}

theorem Legal.more (h : Legal E R k P) (l : k ≤ i) : Legal E R i P :=
  ⟨h.mobile,fun _ m => (h.pins m).trans l⟩

theorem legal_clear (w : Width E P) (h : Clear E P R) : Legal E R 0 P := by
  constructor
  · intro X x
    apply le_trans _ (w x)
    apply card_le_card
    intro Y y
    obtain ⟨a,n,r⟩ := mem_redSet.mp y
    exact mem_redSet.mpr ⟨(mem_union.mp a).resolve_right (fun k => h x k r),n,r⟩
  intro X x
  rw [nonpos_iff_eq_zero,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro Y y
  obtain ⟨a,_,r⟩ := mem_redSet.mp y
  exact h a x r.symm

theorem clear_projection (w : Width E P) (D : Vertices)
    (h : ∀ X ∈ P, (D ∩ X).Nonempty → ∀ A ∈ R, ¬ Red E A X) :
    Legal E R 0 (restrict P D) := by
  apply legal_clear (w.restrict D)
  intro X x A a r
  obtain ⟨v,Y,y,rfl⟩ := mem_restrict.mp x
  exact h Y y (by rwa [inter_comm]) A a (r.symm.mono (Subset.refl _) inter_subset_left)

theorem projection_mobile (_p : Parts V P) (w : Width E P) (s : S ∈ P)
    (l : A ⊆ S) (d : Disjoint S D) (x : X ∈ restrict P D) :
    (redSet E (restrict P D ∪ {A}) X).card ≤ 2 := by
  obtain ⟨m,Y,y,rfl⟩ := mem_restrict.mp x
  apply le_trans _ (w y)
  apply card_le_card_of_surjOn (fun Z => if Z = S then A else Z ∩ D)
  intro Z z
  obtain ⟨a,n,r⟩ := mem_redSet.mp z
  rcases mem_union.mp a with u|u
  · obtain ⟨g,B,b,rfl⟩ := mem_restrict.mp u
    have ne : B ≠ S := by
      obtain ⟨_,v⟩ := g
      exact fun e => disjoint_left.mp d (e ▸ (mem_inter.mp v).1) (mem_inter.mp v).2
    exact ⟨B,mem_redSet.mpr ⟨b,fun e => n (by rw [e]),
      r.mono inter_subset_left inter_subset_left⟩,if_neg ne⟩
  obtain rfl := mem_singleton.mp u
  obtain ⟨_,v⟩ := m
  have ne : S ≠ Y := fun e => disjoint_left.mp d (e.symm ▸ (mem_inter.mp v).1) (mem_inter.mp v).2
  exact ⟨S,mem_redSet.mpr ⟨s,ne,r.mono inter_subset_left l⟩,if_pos rfl⟩

theorem projection_legal (p : Parts V P) (w : Width E P) (s : S ∈ P)
    (l : A ⊆ S) (d : Disjoint S D)
    (budget : (redSet E (restrict P D) A).card ≤ k) :
    Legal E {A} k (restrict P D) :=
  ⟨fun _ m => projection_mobile p w s l d m,fun _ m => mem_singleton.mp m ▸ budget⟩

theorem pin_bound (_s : S ∈ P) (l : A ⊆ S) (d : Disjoint S D) :
    (redSet E (restrict P D) A).card ≤ (near (redSet E P S) D).card := by
  apply card_le_card_of_surjOn (fun Y => Y ∩ D)
  intro X x
  obtain ⟨u,_,r⟩ := mem_redSet.mp x
  obtain ⟨m,Y,y,rfl⟩ := mem_restrict.mp u
  obtain ⟨_,v⟩ := m
  have ne : Y ≠ S := fun e => disjoint_left.mp d (e ▸ (mem_inter.mp v).1) (mem_inter.mp v).2
  exact ⟨Y,mem_near.mpr ⟨mem_redSet.mpr ⟨y,ne,r.mono l inter_subset_left⟩,⟨_,v⟩⟩,rfl⟩

theorem projection_two (p : Parts V P) (w : Width E P) (s : S ∈ P)
    (l : A ⊆ S) (d : Disjoint S D) : Legal E {A} 2 (restrict P D) :=
  projection_legal p w s l d ((pin_bound s l d).trans ((card_le_card (near_subset _ _)).trans (w s)))

theorem projection_one (p : Parts V P) (w : Width E P) (s : S ∈ P)
    (l : A ⊆ S) (d : Disjoint S D) (b : B ∈ redSet E P S) (e : Disjoint B D) :
    Legal E {A} 1 (restrict P D) := by
  apply projection_legal p w s l d
  refine (pin_bound s l d).trans ?_
  have z : near (redSet E P S) D ⊆ (redSet E P S).erase B := by
    intro Y y
    obtain ⟨v,_,m⟩ := mem_near.mp y
    exact mem_erase.mpr ⟨fun f => disjoint_left.mp e (f ▸ (mem_inter.mp m).1)
      (mem_inter.mp m).2,v⟩
  apply (card_le_card z).trans
  rw [card_erase_of_mem b]
  have := w s
  omega

end
end Lax715214Proofs
