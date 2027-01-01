import Lax715214Proofs.TwoScales

/-! The boundary red edge fixes the orientation of a later exposed pair. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B M D T S : Vertices} {P Q L K : Family}

theorem Exposed.align (p : Parts V Q) (w : Width E Q) (sep : Separated W Q)
    (r : Refines P Q) (l : L ⊆ comps E W) (large : 1 < L.card)
    (h : Exposed E W P K X Y S) (g : Exposed E W Q L A B T)
    (d : D ∈ K) (f : D ∈ L) : X ⊆ A ∧ Y ⊆ B ∧ S ⊆ T := by
  have a := g.shared.1
  have b := g.shared.2.1
  have aw := (g.shared.broad sep l large).1
  have bw := (g.shared.symm.broad sep l large).1
  obtain ⟨s,_,c⟩ := mem_redSet.mp h.boundary
  obtain ⟨Z,z,sz⟩ := r s
  have za : Z ≠ A := fun e => h.outside (sz.trans (e.symm ▸ aw))
  have zb : Z ≠ B := fun e => h.outside (sz.trans (e.symm ▸ bw))
  have k := h.shared.2.2.2 D d
  obtain ⟨_,u⟩ := k.left
  have xa : X ⊆ A := by
    rcases mem_union.mp (g.inside _ f (mem_inter.mp u).1) with m|m
    · have xb := r.to p h.shared.1 b (mem_inter.mp u).2 m
      exact (za (g.spare (mem_redSet.mpr ⟨z,zb,c.mono xb sz⟩))).elim
    exact r.to p h.shared.1 a (mem_inter.mp u).2 m
  have st : S ⊆ T := by
    have bt : B ≠ T := fun e => g.outside (e ▸ bw)
    have eq := (w.two a (g.shared.red sep l large) g.boundary bt
      (mem_redSet.mpr ⟨z,za,c.mono xa sz⟩)).resolve_left zb
    exact eq ▸ sz
  refine ⟨xa,?_,st⟩
  obtain ⟨_,v⟩ := (g.shared.2.2.2 D f).symm.left
  rcases mem_union.mp (h.inside _ d (mem_inter.mp v).1) with m|m
  · exact r.to p h.shared.2.1 b m (mem_inter.mp v).2
  exact (g.shared.2.2.1 (p.unique a b (xa m) (mem_inter.mp v).2)).elim

theorem Exposed.donor (w : Width E P)
    (h : Exposed E W P K X Y S) (L : Family)
    (size : 500 ≤ L.card) (small : ∀ Z ∈ P, (near L Z).card ≤ 22) :
    ∃ D ∈ L, Disjoint D X ∧ Disjoint D Y ∧
      ∀ Z ∈ redSet E P S, Disjoint D Z := by
  have s := (mem_redSet.mp h.boundary).1
  let R := insert X (insert Y (redSet E P S))
  have r : R ⊆ P := insert_subset h.shared.1 (insert_subset h.shared.2.1 (redSet_sub _ _ _))
  have k : R.card ≤ 4 := (card_insert_le _ _).trans (by
    have := card_insert_le Y (redSet E P S)
    have := w s
    omega)
  have z := (card_biUnion_le_card_mul R (near L) 22
    (fun _ m => small _ (r m))).trans (Nat.mul_le_mul_right _ k)
  obtain ⟨D,d,n⟩ := not_subset.mp (show ¬ L ⊆ R.biUnion (near L) from
    fun sub => by have := card_le_card sub;omega)
  have dis (Z) (a : Z ∈ R) : Disjoint D Z := disjoint_left.mpr fun v m u =>
    n (mem_biUnion.mpr ⟨Z,a,mem_near.mpr ⟨d,v,mem_inter.mpr ⟨m,u⟩⟩⟩)
  exact ⟨D,d,dis X (mem_insert_self _ _),dis Y (mem_insert_of_mem (mem_insert_self _ _)),
    fun _ m => dis _ (mem_insert_of_mem (mem_insert_of_mem m))⟩

end
end Lax715214Proofs
