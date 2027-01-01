import Lax715214Proofs.Visits

/-! Strict overhang is impossible while the collecting part is
red-adjacent to the boundary. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B M D T S : Vertices} {P Q L K : Family}
    {H : History E V} {i j : ℕ}

theorem Corridor.overhang (H : History E V) (wv : W ⊆ V) (sep : Separated W (H.part (i+1)))
    (d : D ∈ comps E W) (t : T ∈ comps E W) (n : D ≠ T)
    (x : X ∈ H.part i) (a : A ∈ H.part i) (xa : X ≠ A)
    (step : H.part (i+1) = merge (H.part i) X A)
    (h : Corridor E W (H.part (i+1)) (X ∪ A) Y S) (edge : Across E D A Y)
    (tx : (T ∩ X).Nonempty) (no : ¬ T ⊆ X ∪ A ∪ Y) : False := by
  have p := H.parts i
  have q := H.parts (i+1)
  have w := H.width (i+1)
  have keep {B} (b : B ∈ H.part (i+1)) (ne : B ≠ X ∪ A) : B ∈ H.part i :=
    ((mem_merge.mp (step ▸ b)).resolve_left ne).1
  have aux {B} (b : B ∈ H.part (i+1)) (ne : B ≠ X ∪ A) : B ≠ X ∧ B ≠ A := by
    obtain ⟨_,u⟩ := q.ne b
    have k := disjoint_left.mp (q.disj b h.left ne) u
    exact ⟨fun e => k (mem_union_left _ (e ▸ u)),fun e => k (mem_union_right _ (e ▸ u))⟩
  have y := keep h.right h.ne.symm
  obtain ⟨yx,ya⟩ := aux h.right h.ne.symm
  obtain ⟨v,m⟩ := tx
  have start : v ∈ T ∩ (X ∪ (A ∪ Y)) :=
    mem_inter.mpr ⟨(mem_inter.mp m).1,mem_union_left _ (mem_inter.mp m).2⟩
  rw [union_assoc] at no
  obtain ⟨u,b,r,c,path,e⟩ := (comp_conn t).first_exit start no
  rw [← union_assoc] at c
  have rw' := (comps_parts _ _).sub t (mem_sdiff.mp c).1
  obtain ⟨Z,z,rz⟩ := q.cover (wv rw')
  have zw := sep z rz rw'
  have nz := (mem_sdiff.mp c).2
  have zy : Z ≠ Y := fun k => nz (mem_union_right _ (k ▸ rz))
  have zm : Z ≠ X ∪ A := fun k => nz (mem_union_left _ (k ▸ rz))
  have z' := keep z zm
  obtain ⟨zx,za⟩ := aux z zm
  have clear : ¬ Link E (X ∪ A) Z := fun l => zy (h.next w z zw zm l)
  have uy : u ∈ Y := by
    have ub := (mem_inter.mp b).2
    rw [← union_assoc] at ub
    exact (mem_union.mp ub).resolve_left fun k => clear ⟨_,k,_,rz,e⟩
  have ay := mem_redSet.mpr ⟨a,ya.symm,h.by'.red (subset_union_right.trans h.bx.1)
    edge.symm.link⟩
  have zy' := mem_redSet.mpr ⟨z',zy,h.by'.red zw ⟨_,uy,_,rz,e⟩⟩
  have non : ¬ Link E X Y := by
    intro k
    have r := mem_redSet.mpr ⟨x,yx.symm,h.by'.red (subset_union_left.trans h.bx.1) k.symm⟩
    exact ((H.width i).two y zy' ay za r).elim zx.symm xa
  have endU := mem_inter.mpr ⟨(mem_inter.mp b).1,mem_union_right A uy⟩
  obtain ⟨_,k,_,l,f,g⟩ := reach_middle m endU path
    (disjoint_union_right.mpr ⟨p.disj x a xa,p.disj x y yx.symm⟩)
  have arm : Arm E T X (A ∪ Y) Z :=
    ⟨_,k,_,mem_inter.mpr ⟨(mem_sdiff.mp c).1,rz⟩,_,l,_,endU,f,g,e⟩
  obtain ⟨s,o⟩ := arm.through
    (disjoint_union_left.mpr ⟨p.disj a x xa.symm,p.disj y x yx⟩)
    (disjoint_union_left.mpr ⟨p.disj a z' za.symm,p.disj y z' zy.symm⟩)
    non (fun k => clear (k.symm.mono subset_union_right (Subset.refl _)))
  exact no_double_pass H wv t d n.symm (sep.earlier (H.refines (Nat.le_succ i))) a y ya.symm
    ⟨s,edge,o⟩

end
end Lax715214Proofs
