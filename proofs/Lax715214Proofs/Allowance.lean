import Lax715214Proofs.Contact

/-! If the boundary is still busy after first contact, none of the
donor pieces could have needed a second slot before it. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B M D T S : Vertices} {P Q L K : Family}

theorem Corridor.allowance (h : Corridor E W P X Y S) (p : Parts V P)
    (w : Width E P) (sep : Separated W P) (d : D ⊆ W)
    (u : U ∈ P) (n : X ≠ U) (hom : ¬ Red E S Y)
    (before : Disjoint D X) (cover : D ⊆ X ∪ U ∪ Y)
    (busy : ¬ Only E (merge P X U) S (X ∪ U)) :
    ∀ A ∈ P, (D ∩ A).Nonempty → ¬ Red E S A := by
  intro A a m r
  obtain ⟨v,k⟩ := m
  have vD := (mem_inter.mp k).1
  have va := (mem_inter.mp k).2
  have sa : S ≠ A := fun e => h.out (e.symm ▸ sep a va (d vD))
  rcases mem_union.mp (cover vD) with b|b
  · have vu := (mem_union.mp b).resolve_left (disjoint_left.mp before vD)
    obtain rfl := p.unique a u va vu
    exact busy (Only.after w h.station h.left u n h.xs.symm sa (mem_redSet.mp h.pinned).2.2 r)
  obtain rfl := p.unique h.right a b va
  exact hom r

theorem no_earlier_slot (r : Refines P Q) (s : S ⊆ T)
    (free : ∀ A ∈ Q, (D ∩ A).Nonempty → ¬ Red E T A) :
    ∀ A ∈ P, (D ∩ A).Nonempty → ¬ Red E S A := by
  intro A a m red
  obtain ⟨B,b,l⟩ := r a
  exact free B b (m.mono (inter_subset_inter (Subset.refl _) l)) (red.mono s l)

end
end Lax715214Proofs
