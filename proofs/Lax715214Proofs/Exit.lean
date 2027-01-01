import Lax715214Proofs.Shared

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B M D T : Vertices} {P Q L : Family} {x y : ℕ}

theorem Conn.first_exit (c : Conn E D) (a : x ∈ D ∩ X) (n : ¬ D ⊆ X) :
    ∃ z ∈ D ∩ X, ∃ v ∈ D \ X, Path E (D ∩ X) x z ∧ Adj E z v := by
  obtain ⟨y,b,k⟩ := not_subset.mp n
  let goal := ∃ z ∈ D ∩ X, ∃ v ∈ D \ X, Path E (D ∩ X) x z ∧ Adj E z v
  suffices goal ∨ y ∈ D ∩ X ∧ Path E (D ∩ X) x y from
    this.resolve_right fun m => k (mem_inter.mp m.1).2
  refine (c.2 x (mem_inter.mp a).1 y b).induct
    (p := fun v => goal ∨ v ∈ D ∩ X ∧ Path E (D ∩ X) x v)
    (.inr ⟨a,.refl _ _ _⟩) ?_
  intro u _ v hv e h
  rcases h with g|⟨t,r⟩
  · exact .inl g
  by_cases z : v ∈ X
  · have l := mem_inter.mpr ⟨hv,z⟩
    exact .inr ⟨l,r.step t l e⟩
  exact .inl ⟨_,t,v,mem_sdiff.mpr ⟨hv,z⟩,r,e⟩

theorem reach_middle (a : x ∈ D ∩ X) (b : y ∈ D ∩ M)
    (r : Path E (D ∩ (X ∪ M)) x y) (d : Disjoint X M) :
    ∃ z ∈ D ∩ X, ∃ u ∈ D ∩ M, Adj E z u ∧ Path E (D ∩ M) u y := by
  let via (v : ℕ) := ∃ z ∈ D ∩ X, ∃ u ∈ D ∩ M, Adj E z u ∧ Path E (D ∩ M) u v
  suffices y ∈ D ∩ X ∨ via y from this.resolve_left
    (fun m => disjoint_left.mp d (mem_inter.mp m).2 (mem_inter.mp b).2)
  refine r.induct (p := fun v => v ∈ D ∩ X ∨ via v) (.inl a) ?_
  intro u hu v hv e h
  by_cases z : v ∈ X
  · exact .inl (mem_inter.mpr ⟨(mem_inter.mp hv).1,z⟩)
  have m := mem_inter.mpr ⟨(mem_inter.mp hv).1,(mem_union.mp (mem_inter.mp hv).2).resolve_left z⟩
  by_cases l : u ∈ X
  · exact .inr ⟨u,mem_inter.mpr ⟨(mem_inter.mp hu).1,l⟩,_,m,e,.refl _ _ _⟩
  obtain ⟨w,k,i,t,f,p⟩ := h.resolve_left fun z => l (mem_inter.mp z).2
  exact .inr ⟨_,k,_,t,f,p.step (mem_inter.mpr ⟨(mem_inter.mp hu).1,
    (mem_union.mp (mem_inter.mp hu).2).resolve_left l⟩) m e⟩

theorem escape_arm (p : Parts V P) (wv : W ⊆ V) (sep : Separated W P)
    (d : D ∈ comps E W) (x : X ∈ P) (m : M ∈ P) (ne : X ≠ M)
    (bx : Broad E W X) (bm : Broad E W M) (only : Only E P X M)
    (meet : (D ∩ X).Nonempty) (exit : ¬ D ⊆ X ∪ M) :
    ∃ Y ∈ redSet E P M, Y ≠ X ∧ Y ⊆ W ∧ Arm E D X M Y := by
  obtain ⟨v,hv⟩ := meet
  have a := mem_inter.mpr ⟨(mem_inter.mp hv).1,mem_union_left M (mem_inter.mp hv).2⟩
  obtain ⟨u,hu,z,hz,r,e⟩ := (comp_conn d).first_exit a exit
  have zw := (comps_parts _ _).sub d (mem_sdiff.mp hz).1
  obtain ⟨Y,y,s⟩ := p.cover (wv zw)
  have yw := sep y s zw
  have yx : Y ≠ X := fun k => (mem_sdiff.mp hz).2 (mem_union_left _ (k ▸ s))
  have ym : Y ≠ M := fun k => (mem_sdiff.mp hz).2 (mem_union_right _ (k ▸ s))
  have um : u ∈ M := (mem_union.mp (mem_inter.mp hu).2).resolve_left fun ux =>
    ym (only (mem_redSet.mpr ⟨y,yx,bx.red yw ⟨_,ux,_,s,e⟩⟩))
  have b := mem_inter.mpr ⟨(mem_inter.mp hu).1,um⟩
  obtain ⟨i,t,j,l,f,k⟩ := reach_middle hv b r (p.disj x m ne)
  exact ⟨_,mem_redSet.mpr ⟨y,ym,bm.red yw ⟨_,um,_,s,e⟩⟩,yx,yw,
    i,t,z,mem_inter.mpr ⟨(mem_sdiff.mp hz).1,s⟩,j,l,u,b,f,k,e⟩

end
end Lax715214Proofs
