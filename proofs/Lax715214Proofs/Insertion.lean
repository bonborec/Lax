import Lax715214Proofs.Scene

/-! Reduction of the deletion rule to the local insertion lemmas. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V S T J D X : Vertices} {bags L : Family} {j i : ℕ}

theorem components_after (m : D ∈ comps E (V \ S)) (n : nbhd E V D = S)
    (t : T ∈ comps E (V \ S)) (ne : D ≠ T) :
    D ∈ comps E ((V \ T) \ S) ∧ nbhd E (V \ T) D = S := by
  have p := comps_parts E (V \ S)
  have dv := diff_sub ((p.sub m).trans sdiff_subset) (p.disj m t ne)
  have eq : nbhd E (V \ T) D = S := by
    ext x
    constructor
    · intro a
      obtain ⟨v,u,h⟩ := mem_nbhd.mp a
      exact n ▸ mem_nbhd.mpr ⟨(mem_sdiff.mp v).1,u,h⟩
    intro a
    obtain ⟨v,u,h⟩ := mem_nbhd.mp (n.symm ▸ a : x ∈ nbhd E V D)
    exact mem_nbhd.mpr ⟨mem_sdiff.mpr ⟨v,fun k => (mem_sdiff.mp (p.sub t k)).2 a⟩,u,h⟩
  exact ⟨eq ▸ (comp_conn m).comp dv,eq⟩

theorem insertion_of_sites (a : SimpleInsertion) (b : PairInsertion) (c : BulkInsertion) :
    InsertionRule := by
  intro E V J bags T hit k fresh q old
  obtain ⟨S,L,t,n,out,size,l⟩ := candidates_spec q
  have p := comps_parts E (V \ S)
  obtain ⟨D,d⟩ := card_pos.mp (show 0 < L.card by omega)
  have ne (X) (x : X ∈ L) : X ≠ T := fun e => out (e ▸ x)
  rcases le_or_gt (supports E S T).card 1 with one|varied
  · exact insert_uniform hit fresh (l D d).1 t (ne D d) (l D d).2.2 one old
  have sv : S ⊆ V \ T := by
    intro x h
    obtain ⟨u,v,_⟩ := mem_nbhd.mp (n.symm ▸ h : x ∈ nbhd E V T)
    exact mem_sdiff.mpr ⟨u,v⟩
  have ns : S.Nonempty := (varying_ne varied).mono (varying_sub _ _ _)
  have sub (X) (x : X ∈ L) := components_after (l X x).1 (l X x).2.1 t (ne _ x)
  obtain ⟨H,full⟩ := old.history
  have nv := (comp_conn (sub D d).1).1.mono ((comps_parts _ _).sub (sub D d).1)
  obtain ⟨j,calm,A,u,B,v,_,eq,z⟩ := H.disruption full sv ns nv T
  have width := H.width (j+1)
  rw [eq] at width
  obtain ⟨X,x,_,mass⟩ := crowded (H.parts j) calm u v z width size out t
    (fun Y y => ⟨(l Y y).1,(l Y y).2.1,congrArg Prod.fst (l Y y).2.2⟩)
  have e := sdiff_union_of_subset ((p.sub t).trans sdiff_subset)
  have scene : Scene H S T J bags L j :=
    ⟨full,hit.mono sdiff_subset,sv,disjoint_sdiff_self_left,by rwa [e],k,
      by rwa [e],by rwa [e],varied,fun _ y => (sub _ y).1,fun _ y => (sub _ y).2,
      fun _ y => (l _ y).2.2,calm⟩
  exact e ▸ scene.insert x mass a b c

end
end Lax715214Proofs
