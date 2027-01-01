import Lax715214Proofs.Shape
import Lax715214Proofs.CutList
import Lax528502Proofs.HierarchyTree

namespace Lax715214Proofs
open Finset Classical Lax228581.TwinWidth Lax528502.Fringes
open Lax528502.PartitionHierarchy Lax528502Proofs.HierarchyTree
open Lax528502Proofs.AuxiliaryParts
open Lax528502Proofs.PartitionHierarchy (mem_constituents)
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {E : Edges} {V U : Vertices} {bags : Family} {e : α ↪ ℕ}
    {H : History E (univ.map e)} {S : PartitionSequence G 2}

theorem parts_children (e : α ↪ ℕ) {i : ℕ} (hi : i < S.stepCount)
    {Y : Finset α} (hy : Y ∈ auxiliary G S (i+1)) :
    Parts (Y.map e) (number e (constituents G S i Y)) := by
  obtain ⟨_,cov⟩ := child_bound G S i hi Y hy
  have p := auxiliary_parts S hi.le
  refine ⟨?_,?_,?_,?_⟩
  · intro T ht
    obtain ⟨T,t,rfl⟩ := mem_number.mp ht
    exact (p.nonempty _ (mem_constituents.mp t).1).map
  · intro T ht
    obtain ⟨T,t,rfl⟩ := mem_number.mp ht
    exact map_subset_map.mpr (mem_constituents.mp t).2
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    rw [← cov] at hv
    obtain ⟨T,t,k⟩ := mem_biUnion.mp hv
    exact ⟨_,number_mem.mpr t,mem_map_of_mem e k⟩
  · intro T D t d v vt vd
    obtain ⟨T,t',rfl⟩ := mem_number.mp t
    obtain ⟨D,d',rfl⟩ := mem_number.mp d
    obtain ⟨x,hx,rfl⟩ := mem_map.mp vt
    rw [p.unique (mem_constituents.mp t').1 (mem_constituents.mp d').1 hx ((mem_map' e).mp vd)]

theorem Numbers.hierarchy (h : Numbers E G e) (hs : ∀ i, number e (S.partition i) = H.part i)
    (allowed : Family) (ok : ∀ i ≤ S.stepCount, ∀ A ∈ auxiliary G S i, A.map e ∈ allowed)
    (p : Vertices → Prop)
    (leaf : ∀ x, {x} ∈ allowed → Shape H {x} → p {x})
    (node : ∀ X ∈ allowed, Shape H X → ∀ F, Parts X F → F.card ≤ 5 →
      (∀ T ∈ F, T ∈ allowed ∧ p T) → p X)
    (ne : (univ.map e).Nonempty) : p (univ.map e) := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨a,_,_⟩ := mem_map.mp hx
  let _ : Nonempty α := ⟨a⟩
  suffices ∀ i ≤ S.stepCount, ∀ A ∈ auxiliary G S i, p (A.map e) from
    this _ le_rfl _ (ends S)
  intro i hi
  induction i with
  | zero =>
    intro A ha
    have mem := ok 0 hi A ha
    have sh := h.shape hs hi ha
    rw [starts] at ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    rw [map_singleton] at mem sh ⊢
    exact leaf _ mem sh
  | succ i ih =>
    intro A ha
    have le : i ≤ S.stepCount := Nat.le_of_succ_le hi
    apply node _ (ok _ hi _ ha) (h.shape hs hi ha) _ (parts_children e hi ha)
    · rw [number_card]
      exact (child_bound G S i hi _ ha).1
    intro T ht
    obtain ⟨T,t,rfl⟩ := mem_number.mp ht
    have m := (mem_constituents.mp t).1
    exact ⟨ok _ le _ m,ih le _ m⟩

theorem History.hierarchy_aux (g : Numbers E G e) (hv : univ.map e = V)
    (allowed : Family)
    (ok : ∀ S : PartitionSequence G 2, ∀ i ≤ S.stepCount,
      ∀ A ∈ auxiliary G S i, A.map e ∈ allowed)
    (K : History E V) (full : K.Full) (p : Vertices → Prop)
    (leaf : ∀ x, {x} ∈ allowed → Shape K {x} → p {x})
    (node : ∀ X ∈ allowed, Shape K X → ∀ F, Parts X F → F.card ≤ 5 →
      (∀ T ∈ F, T ∈ allowed ∧ p T) → p X)
    (ne : V.Nonempty) : p V := by
  subst V
  obtain ⟨S,_,hs⟩ := g.sequence K full
  exact g.hierarchy hs _ (ok S) p leaf node ne

/-- Induction over the auxiliary partitions. The hierarchy is a
completeness witness only and is never supplied to the program. -/
theorem History.hierarchy (K : History E V) (full : K.Full) (hit : Hits E U bags) (uv : U ⊆ V)
    (p : Vertices → Prop)
    (leaf : ∀ x, {x} ∈ cuts E V U bags → Shape K {x} → p {x})
    (node : ∀ X ∈ cuts E V U bags, Shape K X → ∀ F, Parts X F → F.card ≤ 5 →
      (∀ T ∈ F, T ∈ cuts E V U bags ∧ p T) → p X)
    (ne : V.Nonempty) : p V := by
  apply hierarchy_aux (graph_numbers E V) (univ_subNumber V) _ _ K full p leaf node ne
  intro S i hi A ha
  obtain ⟨cover⟩ := four_chains _ S i hi A ha
  exact cuts_chain hit uv cover

end
end Lax715214Proofs
