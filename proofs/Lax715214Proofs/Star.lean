import Lax715214Proofs.Paint

/-! Insertion using the experiment without auxiliary vertices. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V S T J D X Y U Z C : Vertices} {bags L F P : Family}
    {j : ℕ} {H : History E V}

structure Star (E : Edges) (W : Vertices) (P : Family) (D C : Vertices) : Prop where
  size : (near P D).card ≤ 3
  broad : ∀ ⦃X⦄, X ∈ near P D → Broad E W X
  plain : ∀ ⦃X⦄, X ∈ near P D → Plain E W P X
  leaves : ∀ ⦃X⦄, X ∈ near P D → X ≠ C → Only E P X C

theorem Parts.cross_bij (p : Parts V P) (D : Vertices) :
    Bij (near P D) (restrict P D) (fun X => X ∩ D) := by
  refine ⟨fun _ a => near_key a,fun _ _ a b => (p.key_inj a b).mp,?_⟩
  intro X x
  obtain ⟨A,a,rfl⟩ := key_near x
  exact ⟨_,a,rfl⟩

theorem augment_fit {b : Vertices → Vertices} (x : X ∈ P) (y : Y ∈ P) (ne : X ≠ Y)
    (side : ∀ X ∈ P, ∀ Y ∈ F, color E X (b Y) ⊆ color E X Y)
    (pair : ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → color E (b X) (b Y) ⊆ color E X Y) :
    color E (augment b F X) (augment b F Y) ⊆ color E X Y := by
  have aux (a : X ∈ F) : color E (b X) Y ⊆ color E X Y := by
    rw [color_comm,color_comm E X Y]
    exact side _ y _ a
  unfold augment
  split <;> split
  · rename_i u v
    rw [color_union,color_union_right,color_union_right]
    exact union_subset (union_subset (Subset.refl _) (side _ x _ v))
      (union_subset (aux u) (pair _ u _ v ne))
  · rename_i u _
    rw [color_union]
    exact union_subset (Subset.refl _) (aux u)
  · rename_i _ v
    rw [color_union_right]
    exact union_subset (Subset.refl _) (side _ x _ v)
  exact Subset.rfl

theorem Scene.star (s : Scene H S T J bags L j) (d : D ∈ L)
    (h : Star E (V \ S) (H.part j) D C) : Accept E (V ∪ T) := by
  have dv := ((comps_parts _ _).sub (s.members d)).trans sdiff_subset
  have z := (H.fromStart j).project (singles_parts _) D
  rw [restrict_singles dv] at z
  have p := H.parts j
  have key := p.cross_bij D
  obtain ⟨R,k,b,u,row,col⟩ := isolation (s.equal _ d) (s.hit.mono dv)
    (comp_conn (s.members d)).1 (s.fresh.mono_left (dv.trans subset_union_left))
    (s.fresh.mono_left subset_union_right) z (key.card.symm.trans_le (h.size.trans (by decide)))
  let f := fun X : Vertices => b (X ∩ D)
  have bij : Bij (near (H.part j) D) R f := u.comp key
  have q := k.parts (singles_parts _)
  have rows (X) (x : X ∈ near (H.part j) D) (v) (a : v ∈ S) :
      color E (f X) {v} ⊆ color E X {v} := by
    unfold f
    rw [← row _ (key.mem x) _ a]
    exact color_mono E inter_subset_left (Subset.refl _)
  have clear : Clear E (H.part j) R := by
    intro X x Y y
    obtain ⟨_,a,rfl⟩ := bij.onto y
    exact s.clean x (mem_near.mp a).1 (h.broad a) (h.plain a) (q.sub y) (rows _ a)
  have prep := k.wait (singles_parts _) p s.apart.symm (H.width j) clear.symm
  rw [union_comm _ (H.part j),union_comm R] at prep
  have start := s.wait.trans prep
  have fit : Patches E V T (H.part j) (near (H.part j) D) f C := by
    refine ⟨p,by rwa [bij.image],s.apart,near_subset _ _,by rw [bij.image];exact bij,h.size,
      by rwa [bij.image],fun _ a n => h.leaves a n,?_⟩
    intro X x Y y n
    apply augment_fit x y n
    · exact fun _ a _ m => s.paint a (mem_near.mp m).1 (h.broad m) (q.sub (bij.mem m)) (rows _ m)
    intro A a B m _
    unfold f
    rw [← col _ (key.mem a) _ (key.mem m)]
    exact color_mono _ inter_subset_left inter_subset_left
  have end' := fit.finish (H.width j) s.tail
  rw [bij.image] at end'
  obtain ⟨_,r,l⟩ := end'
  exact ⟨_,start.trans r,l⟩

end
end Lax715214Proofs
