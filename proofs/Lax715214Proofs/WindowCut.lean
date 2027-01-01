import Lax715214Proofs.Buffer

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

def removed (E : Edges) (W X : Vertices) : Vertices :=
  flat (partials (comps E W) X)

theorem removed_sub : removed E W X ⊆ W :=
  flat_sub (comps_parts E W) (fun _ m => (mem_partials.mp m).1)

theorem removed_clear (l : X ⊆ W) (d : Disjoint (removed E W A) X) :
    ¬ Link E (removed E W A) X := by
  rintro ⟨v,m,w,h,e⟩
  obtain ⟨D,k,vD⟩ := mem_flat.mp m
  exact disjoint_left.mp d (mem_flat.mpr ⟨_,k,comp_step (mem_partials.mp k).1 vD (l h) e⟩) h

theorem window_clear (aw : A ⊆ W) (l : Y ⊆ W) (d : Disjoint A Y) :
    ¬ Link E (A \ removed E W A) Y := by
  rintro ⟨v,m,w,h,e⟩
  obtain ⟨D,k,wD⟩ := (comps_parts E W).cover (l h)
  have mv := mem_sdiff.mp m
  have vD := comp_step k wD (aw mv.1) e.symm
  apply mv.2
  exact mem_flat.mpr ⟨_,mem_partials.mpr ⟨k,⟨_,mem_inter.mpr ⟨vD,mv.1⟩⟩,
    fun s => disjoint_right.mp d h (s wD)⟩,vD⟩

variable {G : ℕ → Vertices} {a t b : ℕ} {free : ℕ → Prop}

theorem Window.removed (w : Window E W G K free a t b) :
    Disjoint (removed E W (G t)) (G a) ∧ removed E W (G t) ⊆ G b := by
  constructor
  · apply disjoint_left.mpr
    intro v r q
    obtain ⟨D,d,u⟩ := mem_flat.mp r
    obtain ⟨m,n⟩ := mem_partials.mp d
    exact disjoint_left.mp (w.clean D m n).1 u q
  intro v r
  obtain ⟨D,d,u⟩ := mem_flat.mp r
  obtain ⟨m,n⟩ := mem_partials.mp d
  exact (w.clean D m n).2 u

theorem complete_rect (h : ∀ x ∈ X, ∀ y ∈ Y, Adj E x y) :
    color E X Y ⊆ {1} := by
  intro i m
  obtain ⟨x,a,y,b,rfl⟩ := mem_color.mp m
  exact mem_singleton.mpr (ink_one.mpr (h x a y b))

theorem uniform_fit {G : ℕ → Vertices} (s : Scene H S T J bags L j)
    (band : Band H S C G a b) (w : Window E (V \ S) G K free a t b)
    (bj : b ≤ j) (f : Follows H G) (zf : Z ⊆ T ∪ removed E (V \ S) (G t) ∪
      (G t \ removed E (V \ S) (G t)))
    (x : (G t \ removed E (V \ S) (G t)).Nonempty)
    (red : Red E (G t \ removed E (V \ S) (G t)) (varying E S C))
    (c : C ∈ L)
    (u : Y ∈ restrict (H.part t) (V \ removed E (V \ S) (G t)))
    (n : Y ≠ G t \ removed E (V \ S) (G t)) :
    color E Y Z ⊆ color E Y (G t \ removed E (V \ S) (G t)) := by
  let R := removed E (V \ S) (G t)
  let A := G t \ R
  let B := varying E S C
  have r := w.removed.2
  have pt := band.pin t w.start w.stop
  obtain ⟨yn,M,m,hy⟩ := mem_restrict.mp u
  have yd : Disjoint R Y := disjoint_sdiff_self_right.mono_right (hy ▸ inter_subset_right)
  have ha : G t ∩ (V \ R) = A := by
    ext v
    simp only [A,mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,pt.bx.1.trans sdiff_subset h.1,h.2⟩⟩
  have ne : M ≠ G t := fun e => n (hy.symm.trans ((congrArg (· ∩ (V \ R)) e).trans ha))
  have side := s.early (w.stop.trans bj)
  rcases side.part_cases m with ms|mw
  · by_cases eq : M = B
    · have hY : Y = B := by
        rw [← hy,eq]
        exact inter_eq_left.mpr (diff_sub ((varying_sub _ _ _).trans s.sv)
          (disjoint_sdiff_self_right.mono_left (varying_sub E S C) |>.mono_right
            (removed_sub (E := E) (W := V \ S) (X := G t))))
      rw [hY,color_comm E B (G t \ R),red.full]
      exact color_sub _ _ _
    have ts' : Y ⊆ S \ B := diff_sub (hy ▸ inter_subset_left.trans ms)
      ((H.parts t).disj m pt.station eq |>.mono_left (hy ▸ inter_subset_left))
    have full : ∀ v ∈ Y, ∀ w' ∈ G b, Adj E v w' := fun v vv w' ww =>
      (band.full b (w.start.trans w.stop) le_rfl w' ww v (mem_sdiff.mp (ts' vv)).1
        (mem_sdiff.mp (ts' vv)).2).symm
    obtain ⟨v,vv⟩ := yn
    obtain ⟨w',ww⟩ := x
    have seed := ink_mem E vv ww
    rw [ink_one.mpr (full v vv _ (f.2 w.stop (mem_sdiff.mp ww).1))] at seed
    apply Subset.trans _ (singleton_subset_iff.mpr seed)
    apply complete_rect
    intro v vY y yZ
    rcases mem_union.mp (zf yZ) with k|k
    · rcases mem_union.mp k with h|h
      · exact (constant_one s.nbr (mem_sdiff.mp (ts' vY)).1 (by
          rw [← varying_eq (s.support c)]
          exact (mem_sdiff.mp (ts' vY)).2) h).symm
      exact full _ vY _ (r h)
    exact full _ vY _ (f.2 w.stop (mem_sdiff.mp k).1)
  have yw : Y ⊆ V \ S := hy ▸ inter_subset_left.trans mw
  have yA : Disjoint (G t) Y := ((H.parts t).disj pt.left m ne.symm).mono_right (hy ▸ inter_subset_left)
  have none := window_clear (E := E) pt.bx.1 yw yA
  rw [no_link_color yn x (fun h => none h.symm)]
  intro i m'
  obtain ⟨v,vY,y,yZ,rfl⟩ := mem_color.mp m'
  apply mem_singleton.mpr
  apply ink_zero.mpr
  intro adj
  rcases mem_union.mp (zf yZ) with k|k
  · rcases mem_union.mp k with h|h
    · exact s.no_link yw (Subset.refl _) ⟨_,vY,_,h,adj⟩
    exact removed_clear yw yd ⟨_,h,_,vY,adj.symm⟩
  exact none ⟨_,k,_,vY,adj.symm⟩

end
end Lax715214Proofs
