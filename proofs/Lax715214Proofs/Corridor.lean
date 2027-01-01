import Lax715214Proofs.Aligned

namespace Lax715214Proofs
open Finset Classical
noncomputable section

/-- Two distinct descendants of an exposed pair and the descendant of
the boundary part consuming a red slot at the first one. -/
structure Corridor (E : Edges) (W : Vertices) (P : Family) (X Y S : Vertices) : Prop where
  left : X ∈ P
  right : Y ∈ P
  bx : Broad E W X
  by' : Broad E W Y
  edge : Y ∈ redSet E P X
  pin : S ∈ redSet E P X
  out : ¬ S ⊆ W

variable {E : Edges} {V W X Y Z U A B M D T S : Vertices} {P Q L K : Family}

theorem Exposed.corridor (h : Exposed E W P L X Y S) (sep : Separated W P)
    (l : L ⊆ comps E W) (large : 1 < L.card) : Corridor E W P X Y S :=
  ⟨h.shared.1,h.shared.2.1,h.shared.broad sep l large,h.shared.symm.broad sep l large,
    h.shared.red sep l large,h.boundary,h.outside⟩

namespace Corridor

theorem ne (h : Corridor E W P X Y S) : X ≠ Y := (mem_redSet.mp h.edge).2.1.symm
theorem ys (h : Corridor E W P X Y S) : Y ≠ S := fun e => h.out (e ▸ h.by'.1)
theorem xs (h : Corridor E W P X Y S) : X ≠ S := (mem_redSet.mp h.pin).2.1.symm
theorem station (h : Corridor E W P X Y S) : S ∈ P := (mem_redSet.mp h.pin).1
theorem pinned (h : Corridor E W P X Y S) : X ∈ redSet E P S :=
  mem_redSet.mpr ⟨h.left,h.xs,(mem_redSet.mp h.pin).2.2.symm⟩
theorem adjacent (h : Corridor E W P X Y S) : X ∈ redSet E P Y :=
  mem_redSet.mpr ⟨h.left,h.ne,(mem_redSet.mp h.edge).2.2.symm⟩

theorem next (h : Corridor E W P X Y S) (w : Width E P)
    (a : A ∈ P) (aw : A ⊆ W) (ax : A ≠ X) (e : Link E X A) : A = Y :=
  (w.two h.left h.edge h.pin h.ys (mem_redSet.mpr ⟨a,ax,h.bx.red aw e⟩)).resolve_right
    fun eq => h.out (eq ▸ aw)

theorem grow (h : Corridor E W P X Y S) (sep : Separated W Q)
    (a : A ∈ Q) (b : B ∈ Q) (t : T ∈ Q) (ab : A ≠ B)
    (xa : X ⊆ A) (yb : Y ⊆ B) (st : S ⊆ T)
    (p : Parts V P) : Corridor E W Q A B T := by
  obtain ⟨_,u⟩ := p.ne h.left
  obtain ⟨_,v⟩ := p.ne h.right
  have aw := sep a (xa u) (h.bx.1 u)
  have bw := sep b (yb v) (h.by'.1 v)
  have nt : ¬ T ⊆ W := fun l => h.out (st.trans l)
  exact ⟨a,b,⟨aw,fun _ d l => h.bx.2 _ d (xa.trans l)⟩,
    ⟨bw,fun _ d l => h.by'.2 _ d (yb.trans l)⟩,
    mem_redSet.mpr ⟨b,ab.symm,(mem_redSet.mp h.edge).2.2.mono xa yb⟩,
    mem_redSet.mpr ⟨t,fun e => nt (e.symm ▸ aw),(mem_redSet.mp h.pin).2.2.mono xa st⟩,nt⟩

theorem exit (h : Corridor E W P X Y S) (p : Parts V P) (w : Width E P) (wv : W ⊆ V)
    (sep : Separated W P) (d : D ∈ comps E W) (m : (D ∩ X).Nonempty) (no : ¬ D ⊆ X) :
    Across E D X Y := by
  obtain ⟨u,i,v,j,e⟩ := (comp_conn d).exit m no
  have vw := (comps_parts _ _).sub d (mem_inter.mp j).1
  obtain ⟨Z,z,k⟩ := p.cover (wv vw)
  have n : Z ≠ X := fun eq => (mem_sdiff.mp (mem_inter.mp j).2).2 (eq ▸ k)
  have eq := h.next w z (sep z k vw) n ⟨_,(mem_inter.mp i).2,_,k,e⟩
  exact ⟨_,i,_,mem_inter.mpr ⟨(mem_inter.mp j).1,eq ▸ k⟩,e⟩

theorem closed (h : Corridor E W P X Y S) (w : Width E P) (k : Only E P Y X) :
    Enclosed E W P {X,Y} := by
  intro A a
  rcases mem_insert.mp a with rfl|a
  · refine ⟨h.left,h.bx,fun Z z l => mem_insert_of_mem (mem_singleton.mpr ?_)⟩
    exact (w.two h.left h.edge h.pin h.ys z).resolve_right fun e => h.out (e ▸ l)
  obtain rfl := mem_singleton.mp a
  exact ⟨h.right,h.by',fun _ z _ => mem_insert.mpr (.inl (k z))⟩

end Corridor
end
end Lax715214Proofs
