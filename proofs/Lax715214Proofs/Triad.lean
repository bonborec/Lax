import Lax715214Proofs.Arms

/-! Local constraints on a three-part path witnessed by two branches. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def Only (E : Edges) (P : Family) (X Y : Vertices) :=
  ∀ ⦃Z⦄, Z ∈ redSet E P X → Z = Y

structure Triad (E : Edges) (W : Vertices) (P : Family) (D T X M Y : Vertices) : Prop where
  left : X ∈ P
  mid : M ∈ P
  right : Y ∈ P
  xm : X ≠ M
  ym : Y ≠ M
  xy : X ≠ Y
  first : Arm E D X M Y
  second : Arm E T X M Y
  bx : Broad E W X
  bm : Broad E W M
  by' : Broad E W Y

variable {E : Edges} {V W X Y Z U A B M D T : Vertices} {P Q L : Family}

theorem Triad.symm (h : Triad E W P D T X M Y) : Triad E W P D T Y M X :=
  ⟨h.right,h.mid,h.left,h.ym,h.xm,h.xy.symm,h.first.symm,h.second.symm,h.by',h.bm,h.bx⟩

theorem Triad.make (sep : Separated W P) (d : D ∈ comps E W) (t : T ∈ comps E W)
    (n : D ≠ T) (x : X ∈ P) (m : M ∈ P) (y : Y ∈ P) (xm : X ≠ M) (ym : Y ≠ M)
    (xy : X ≠ Y) (f : Arm E D X M Y) (g : Arm E T X M Y) : Triad E W P D T X M Y := by
  have aux {Z U} (z : Z ∈ P) (a : Across E D Z U) (b : Across E T Z U) : Broad E W Z := by
    obtain ⟨v,hv⟩ := a.left
    exact broad_of_two d t n
      (sep z (mem_inter.mp hv).2 ((comps_parts _ _).sub d (mem_inter.mp hv).1)) a.left b.left
  exact ⟨x,m,y,xm,ym,xy,f,g,aux x f.edge g.edge,aux m f.edge.symm g.edge.symm,
    aux y f.symm.edge g.symm.edge⟩

theorem Triad.red (h : Triad E W P D T X M Y) : X ∈ redSet E P M :=
  mem_redSet.mpr ⟨h.left,h.xm,h.bm.red h.bx.1 h.first.edge.symm.link⟩

theorem Triad.closed (h : Triad E W P D T X M Y) (w : Width E P)
    (z : Z ∈ redSet E P M) : Z = X ∨ Z = Y := w.two h.mid h.red h.symm.red h.xy z

theorem Only.after (w : Width E P) (x : X ∈ P) (a : A ∈ P) (b : B ∈ P)
    (ab : A ≠ B) (xa : X ≠ A) (xb : X ≠ B) (r : Red E X A) (s : Red E X B) :
    Only E (merge P A B) X (A ∪ B) := by
  intro Z m
  obtain ⟨z,n,t⟩ := mem_redSet.mp m
  rcases mem_merge.mp z with e|⟨k,l,j⟩
  · exact e
  exact ((w.two x (mem_redSet.mpr ⟨a,xa.symm,r⟩) (mem_redSet.mpr ⟨b,xb.symm,s⟩)
    ab (mem_redSet.mpr ⟨k,n,t⟩)).elim l j).elim

theorem Triad.end_child (p : Parts V P) (w : Width E P) (sep : Separated W P)
    (d : D ∈ comps E W) (t : T ∈ comps E W) (n : D ≠ T)
    (a : A ∈ P) (b : B ∈ P) (ab : A ≠ B) (m : M ∈ P) (y : Y ∈ P)
    (h : Triad E W (merge P A B) D T (A ∪ B) M Y) (f : Arm E D A M Y) :
    Triad E W P D T A M Y := by
  have u := p.merge a b
  have aux {Z} (z : Z ∈ P) (sub : Z ⊆ A ∪ B) : Z ≠ M ∧ Z ≠ Y := by
    obtain ⟨_,v⟩ := p.ne z
    exact ⟨fun e => disjoint_left.mp (u.disj h.left h.mid h.xm) (sub v) (e ▸ v),
      fun e => disjoint_left.mp (u.disj h.left h.right h.xy) (sub v) (e ▸ v)⟩
  obtain ⟨am,ay⟩ := aux a subset_union_left
  obtain ⟨bm,by'⟩ := aux b subset_union_right
  refine Triad.make sep d t n a m y am h.ym ay f (h.second.split.resolve_right ?_)
  intro g
  have ra := mem_redSet.mpr ⟨a,am,h.bm.red (subset_union_left.trans h.bx.1) f.edge.symm.link⟩
  have rb := mem_redSet.mpr ⟨b,bm,h.bm.red (subset_union_right.trans h.bx.1) g.edge.symm.link⟩
  have ry := mem_redSet.mpr ⟨y,h.ym,h.bm.red h.by'.1 h.first.symm.edge.symm.link⟩
  exact (w.two m ra rb ab ry).elim ay.symm by'.symm

end
end Lax715214Proofs
