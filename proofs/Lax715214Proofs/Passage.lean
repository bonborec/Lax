import Lax715214Proofs.Branches

/-! A path entering through one of two parts and leaving through
the other can be shortened when one part splits. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def Passage (E : Edges) (D X Y : Vertices) :=
  ∃ x ∈ D ∩ X, ∃ y ∈ D ∩ Y, Path E (D ∩ (X ∪ Y)) x y ∧
    (∃ u ∈ D \ (X ∪ Y), Adj E x u) ∧ (∃ v ∈ D \ (X ∪ Y), Adj E y v)

variable {E : Edges} {V W X Y Z U A B S D T : Vertices} {P Q L : Family} {x y : ℕ}

theorem Passage.symm (h : Passage E D X Y) : Passage E D Y X := by
  obtain ⟨x,a,y,b,p,u,v⟩ := h
  unfold Passage
  rw [union_comm Y X]
  exact ⟨_,b,_,a,p.symm,v,u⟩

theorem Passage.shorten (h : Passage E D (A ∪ B) Y) (no : ¬ Link E B Y)
    (ab : Disjoint A B) (d : Disjoint (A ∪ B) Y) : Passage E D A Y := by
  obtain ⟨x,m,y,n,p,⟨u,i,e⟩,v,j,g⟩ := h
  let R := D ∩ (A ∪ Y)
  let hasEntry := fun t => ∃ a ∈ D ∩ A, Path E R a t ∧ ∃ w ∈ D \ (A ∪ Y), Adj E a w
  have step : ∀ t ∈ D ∩ (A ∪ B ∪ Y), ∀ z ∈ D ∩ (A ∪ B ∪ Y), Adj E t z →
      (t ∈ B ∨ hasEntry t) → z ∈ B ∨ hasEntry z := by
    intro t ht z hz edge k
    by_cases zb : z ∈ B
    · exact .inl zb
    have split : z ∈ A ∨ z ∈ Y :=
      (mem_union.mp (mem_inter.mp hz).2).imp_left fun l => (mem_union.mp l).resolve_right zb
    right
    rcases k with b|⟨a,ma,pa,ha⟩
    · have za := split.resolve_right (fun l => no ⟨_,b,_,l,edge⟩)
      refine ⟨z,mem_inter.mpr ⟨(mem_inter.mp hz).1,za⟩,.refl _ _ _,t,
        mem_sdiff.mpr ⟨(mem_inter.mp ht).1,?_⟩,edge.symm⟩
      intro c
      rcases mem_union.mp c with ta|ty
      · exact disjoint_left.mp ab ta b
      exact disjoint_left.mp d (mem_union_right A b) ty
    have tr : t ∈ R := by
      have l : a ∈ R := mem_inter.mpr ⟨(mem_inter.mp ma).1,mem_union_left _ (mem_inter.mp ma).2⟩
      exact pa.induct l (fun _ _ _ z _ _ => z)
    exact ⟨_,ma,pa.step tr (mem_inter.mpr ⟨(mem_inter.mp hz).1,mem_union.mpr split⟩) edge,ha⟩
  have l : x ∈ B ∨ hasEntry x := by
    rcases mem_union.mp (mem_inter.mp m).2 with a|b
    · exact .inr ⟨_,mem_inter.mpr ⟨(mem_inter.mp m).1,a⟩,.refl _ _ _,u,
        mem_sdiff.mpr ⟨(mem_sdiff.mp i).1,fun k => (mem_sdiff.mp i).2
          (union_subset_union subset_union_left (Subset.refl _) k)⟩,e⟩
    exact .inl b
  obtain ⟨a,ma,pa,ha⟩ := (p.induct l step).resolve_left
    (fun b => disjoint_left.mp d (mem_union_right A b) (mem_inter.mp n).2)
  exact ⟨a,ma,y,n,pa,ha,v,mem_sdiff.mpr ⟨(mem_sdiff.mp j).1,fun k =>
    (mem_sdiff.mp j).2 (union_subset_union subset_union_left (Subset.refl _) k)⟩,g⟩

end
end Lax715214Proofs
