import Lax715214Proofs.WindowPlay

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

theorem Scene.wait_cut {G : ℕ → Vertices} {a t b : ℕ}
    (s : Scene H S T J bags L j)
    (band : Band H S C G a b) (w : Window E (V \ S) G K (SpareAt H G (varying E S C)) a t b)
    (bj : b ≤ j) (h : Interval H (V \ S) (varying E S C) G a b k) :
    Reach E (singles (V ∪ T))
      (restrict (H.part t) (V \ removed E (V \ S) (G t)) ∪
        singles (T ∪ removed E (V \ S) (G t))) := by
  let U := removed E (V \ S) (G t)
  let B := varying E S C
  have hv : U ⊆ V := removed_sub.trans sdiff_subset
  have apart : Disjoint (V \ U) (T ∪ U) := disjoint_union_right.mpr
    ⟨s.apart.mono_left sdiff_subset,disjoint_sdiff_self_left⟩
  have eq : (V \ U) ∪ (T ∪ U) = V ∪ T := by
    rw [union_comm T U,← union_assoc,sdiff_union_of_subset hv]
  have z := (H.fromStart t).project (singles_parts _) (V \ U)
  rw [restrict_singles (sdiff_subset : V \ U ⊆ V)] at z
  have now := s.early (w.stop.trans bj)
  rw [← eq]
  apply wait_singles z apart
  intro X x v m r
  obtain ⟨_,Y,y,e⟩ := mem_restrict.mp x
  have xy : X ⊆ Y := e ▸ inter_subset_left
  have xd : Disjoint U X := disjoint_sdiff_self_right.mono_right (e ▸ inter_subset_right)
  rcases now.part_cases y with ys|yw
  · rcases mem_union.mp m with vt|vu
    · obtain ⟨_,g⟩ := (H.parts t).ne y
      exact (now.calm y g (ys g)).2 _ vt (r.mono xy (Subset.refl _))
    by_cases q : Y = B
    · obtain ⟨Z,z,mz⟩ := (H.parts a).cover (hv vu)
      apply h.clean w.removed.1 w.removed.2 z ⟨_,mem_inter.mpr ⟨vu,mz⟩⟩
      change Red E B Z
      rw [← q]
      exact r.mono xy (singleton_subset_iff.mpr mz)
    have no := (H.parts t).disj y (h.pin t w.start w.stop).station q
    have l := complete_rect (E := E) (Y := ({v} : Vertices)) (fun u (uX : u ∈ X) y' hy' =>
      (band.full b h.le le_rfl y' (mem_singleton.mp hy' ▸ w.removed.2 vu) u (ys (xy uX))
        (disjoint_left.mp no (xy uX))).symm)
    exact (by simpa using l r.1 : False)
  rcases mem_union.mp m with vt|vu
  · exact s.no_link (xy.trans yw) (singleton_subset_iff.mpr vt) (red_iff.mp r).2
  exact removed_clear (xy.trans yw) xd
    (Link.mono (red_iff.mp r).2 (Subset.refl _) (singleton_subset_iff.mpr vu)).symm

end
end Lax715214Proofs
