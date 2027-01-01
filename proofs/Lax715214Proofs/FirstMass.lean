import Lax715214Proofs.Partial

/-! Locating two scales of aggregation. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B M D T : Vertices} {P Q L : Family} {k i j : ℕ}

theorem near_union_eq (L : Family) (X Y : Vertices) : near L (X ∪ Y) = near L X ∪ near L Y := by
  ext D
  simp only [mem_union,mem_near,inter_union_distrib_left,Finset.Nonempty,exists_or]
  tauto

theorem near_singles (l : L ⊆ comps E W) (x : X ∈ singles V) :
    (near L X).card ≤ 1 := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp x
  apply card_le_one.mpr
  intro A a B b
  obtain ⟨m,u,r⟩ := mem_near.mp a
  obtain ⟨n,w,s⟩ := mem_near.mp b
  obtain rfl := mem_singleton.mp (mem_inter.mp r).2
  obtain rfl := mem_singleton.mp (mem_inter.mp s).2
  exact (comps_parts _ _).unique (l m) (l n) (mem_inter.mp r).1 (mem_inter.mp s).1

theorem first_mass (H : History E V) (l : L ⊆ comps E W) (pos : 1 < k)
    (x : X ∈ H.part j) (high : k ≤ (near L X).card) :
    ∃ i ≤ j, (∃ A ∈ H.part i, k ≤ (near L A).card) ∧
      ∀ t ≤ i, ∀ B ∈ H.part t, (near L B).card ≤ 2*(k-1) := by
  let f := fun t => ∃ A ∈ H.part t, k ≤ (near L A).card
  have e : ∃ t, f t := ⟨j,X,x,high⟩
  let i := Nat.find e
  have a : f i := Nat.find_spec e
  have prev (t) (lt : t < i) (B) (b : B ∈ H.part t) : (near L B).card < k :=
    lt_of_not_ge fun g => lt.not_ge (Nat.find_min' e ⟨_,b,g⟩)
  have last (B) (b : B ∈ H.part i) : (near L B).card ≤ 2*(k-1) := by
    rcases eq_zero_or_pos i with z|z
    · rw [z,H.init] at b
      have := near_singles l b
      omega
    let r := i - 1
    have lt : r < i := by unfold r; omega
    rw [show i = r+1 by unfold r;omega] at b
    rcases H.move r with eq|⟨Y,y,Z,u,_,eq⟩
    · have := prev _ lt B (eq.symm ▸ b)
      omega
    rw [eq] at b
    rcases mem_merge.mp b with rfl|⟨v,_⟩
    · rw [near_union_eq]
      exact (card_union_le _ _).trans (by have := prev _ lt _ y;have := prev _ lt _ u;omega)
    have := prev _ lt _ v
    omega
  refine ⟨i,Nat.find_min' e ⟨X,x,high⟩,a,?_⟩
  intro t le B b
  obtain ⟨C,c,r⟩ := H.refines le b
  exact (card_le_card (near_mono _ r)).trans (last C c)

theorem Shared.near_eq (h : Shared E P L X Y) : near L X = L :=
  Subset.antisymm (near_subset _ _) fun D d => mem_near.mpr ⟨d,(h.2.2.2 D d).left⟩

theorem Shared.still_split (p : Parts V P) (h : Shared E P L X Y) (r : Refines Q P)
    (a : A ∈ Q) : partials L A = near L A := by
  apply Subset.antisymm (filter_subset _ _)
  intro D d
  refine mem_filter.mpr ⟨d,fun n => ?_⟩
  have k := h.2.2.2 D (mem_near.mp d).1
  obtain ⟨_,u⟩ := k.left
  obtain ⟨_,v⟩ := k.symm.left
  have ax := r.to p a h.1 (n (mem_inter.mp u).1) (mem_inter.mp u).2
  exact h.2.2.1 (p.unique h.1 h.2.1 (ax (n (mem_inter.mp v).1)) (mem_inter.mp v).2)

end
end Lax715214Proofs
