import Lax715214Proofs.Through

/-! A path between two parts with nonempty interior in a third part. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def Arm (E : Edges) (D X M Y : Vertices) :=
  ∃ x ∈ D ∩ X, ∃ y ∈ D ∩ Y, ∃ u ∈ D ∩ M, ∃ v ∈ D ∩ M,
    Adj E x u ∧ Path E (D ∩ M) u v ∧ Adj E v y

variable {E : Edges} {V W X Y Z U A B M D T : Vertices} {P Q L : Family}

theorem Arm.symm (h : Arm E D X M Y) : Arm E D Y M X := by
  obtain ⟨x,a,y,b,u,c,v,d,e,p,g⟩ := h
  exact ⟨_,b,_,a,_,d,_,c,g.symm,p.symm,e.symm⟩

theorem Arm.edge (h : Arm E D X M Y) : Across E D X M := by
  obtain ⟨x,a,_,_,u,c,_,_,e,_⟩ := h
  exact ⟨_,a,_,c,e⟩

theorem Arm.split (h : Arm E D (A ∪ B) M Y) : Arm E D A M Y ∨ Arm E D B M Y := by
  obtain ⟨x,a,k⟩ := h
  rw [inter_union_distrib_left] at a
  exact (mem_union.mp a).imp (fun m => ⟨_,m,k⟩) (fun m => ⟨_,m,k⟩)

theorem Arm.through (h : Arm E D X (A ∪ B) Y) (xa : Disjoint (A ∪ B) X)
    (ya : Disjoint (A ∪ B) Y) (no : ¬ Link E X B) (other : ¬ Link E Y A) :
    Across E D A B ∧ Passage E D A B := by
  obtain ⟨x,hx,y,hy,u,hu,v,hv,e,p,g⟩ := h
  have a := (mem_union.mp (mem_inter.mp hu).2).resolve_right
    (fun z => no ⟨_,(mem_inter.mp hx).2,_,z,e⟩)
  have b := (mem_union.mp (mem_inter.mp hv).2).resolve_left
    (fun z => other ⟨_,(mem_inter.mp hy).2,_,z,g.symm⟩)
  have exit : v ∉ A := fun z => other ⟨_,(mem_inter.mp hy).2,_,z,g.symm⟩
  obtain ⟨j,r,k,s,f,l,n⟩ := p.cut a exit
  exact ⟨⟨j,mem_inter.mpr ⟨(mem_inter.mp r).1,l⟩,k,mem_inter.mpr ⟨(mem_inter.mp s).1,
    (mem_union.mp (mem_inter.mp s).2).resolve_left n⟩,f⟩,
    u,mem_inter.mpr ⟨(mem_inter.mp hu).1,a⟩,v,mem_inter.mpr ⟨(mem_inter.mp hv).1,b⟩,p,
    ⟨x,mem_sdiff.mpr ⟨(mem_inter.mp hx).1,disjoint_right.mp xa (mem_inter.mp hx).2⟩,e.symm⟩,
    y,mem_sdiff.mpr ⟨(mem_inter.mp hy).1,disjoint_right.mp ya (mem_inter.mp hy).2⟩,g⟩

theorem Arm.retain (h : Arm E D X (A ∪ B) Y) (no : ¬ Link E X B) (ab : ¬ Link E A B) :
    Arm E D X A Y := by
  obtain ⟨x,hx,y,hy,u,hu,v,hv,e,p,g⟩ := h
  have a := (mem_union.mp (mem_inter.mp hu).2).resolve_right
    (fun z => no ⟨_,(mem_inter.mp hx).2,_,z,e⟩)
  have m := mem_inter.mpr ⟨(mem_inter.mp hu).1,a⟩
  have z : v ∈ D ∩ A ∧ Path E (D ∩ A) u v := by
    refine p.induct (p := fun w => w ∈ D ∩ A ∧ Path E (D ∩ A) u w)
      ⟨m,.refl _ _ _⟩ ?_
    intro r _ s hs f k
    have sa := (mem_union.mp (mem_inter.mp hs).2).resolve_right
      (fun z => ab ⟨_,(mem_inter.mp k.1).2,_,z,f⟩)
    have l := mem_inter.mpr ⟨(mem_inter.mp hs).1,sa⟩
    exact ⟨l,k.2.step k.1 l f⟩
  exact ⟨_,hx,_,hy,_,m,_,z.1,e,z.2,g⟩

end
end Lax715214Proofs
