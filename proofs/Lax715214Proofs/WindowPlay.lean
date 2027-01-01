import Lax715214Proofs.CutReplay

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

theorem Play.wait_singletons (h : Play E {B} k (singles D ∪ {A}) {D ∪ A})
    (a : A.Nonempty) (d : Disjoint D A) (apart : Disjoint (D ∪ A) T)
    (pin : ∀ v ∈ T, ¬ Red E B {v}) (clear : ¬ Link E (D ∪ A) T) :
    Play E {B} k (singles (T ∪ D) ∪ {A}) (singles T ∪ {D ∪ A}) := by
  have g : Legal E {B} 0 (singles T) := legal_clear (width_singles _ _) (by
    intro X x Y y
    obtain rfl := mem_singleton.mp y
    obtain ⟨v,u,rfl⟩ := mem_image.mp x
    exact fun r => pin v u r.symm)
  have st := h.add ((singles_parts _).union (singleton_parts a) d) (singles_parts _) apart g (by
    intro X x Y y r
    obtain rfl := mem_singleton.mp x
    exact clear (Link.mono (red_iff.mp r).2 (Subset.refl _) ((singles_parts _).sub y)))
  rw [Nat.add_zero,union_comm (singles D ∪ {A}),← union_assoc,
    ← singles_union,union_comm ({D ∪ A} : Family)] at st
  exact st

variable {G : ℕ → Vertices} {a t b : ℕ}

theorem Scene.window_play (s : Scene H S T J bags L j)
    (w : Window E (V \ S) G K (SpareAt H G (varying E S C)) a t b)
    (bj : b ≤ j) (sub : K ⊆ L) (h : Interval H (V \ S) (varying E S C) G a b k) :
    Play E {varying E S C} k (singles (T ∪ removed E (V \ S) (G t)) ∪ {G t \ removed E (V \ S) (G t)})
      {T ∪ (removed E (V \ S) (G t) ∪ (G t \ removed E (V \ S) (G t)))} := by
  let U := removed E (V \ S) (G t)
  let A := G t \ U
  let B := varying E S C
  have pin := h.pin a le_rfl h.le
  have bs := varying_sub E S C
  have old := s.early (h.le.trans bj)
  have uw : U ⊆ V \ S := removed_sub
  have aw : A ⊆ V \ S := sdiff_subset.trans (h.pin t w.start w.stop).bx.1
  have aA : G a ⊆ A := diff_sub (h.follows.2 w.start) w.removed.1.symm
  have ua : Disjoint U A := disjoint_sdiff_self_right
  have red := (mem_redSet.mp pin.pin).2.2
  have fit (Z) : color E Z B ⊆ color E (G a) B := by rw [red.full];exact color_sub _ _ _
  have an := (H.parts a).ne pin.left
  have bn := (H.parts a).ne pin.station
  have xn := an.mono aA
  have ap : Disjoint B (U ∪ G a) := disjoint_sdiff_self_right.mono bs (union_subset uw pin.bx.1)
  have ap' : Disjoint B (T ∪ G a) := disjoint_union_right.mpr
    ⟨s.apart.mono_left (bs.trans s.sv),disjoint_sdiff_self_right.mono bs pin.bx.1⟩
  have both : U ∪ A ⊆ V \ S := union_subset uw aw
  have sep := s.apart.mono_left (both.trans sdiff_subset)
  have buf := (h.play (uw.trans sdiff_subset) w.removed.1 w.removed.2
    (removed_clear pin.bx.1 w.removed.1)).change_buffer an xn bn w.removed.1 ua ap
    (removed_clear pin.bx.1 w.removed.1) (removed_clear aw ua) (fit A)
  obtain ⟨D,m,da,db⟩ := w.donor
  have d := sub m
  have source := h.play ((s.dv d).trans sdiff_subset) da db
    (component_clear (s.members d) pin.bx.1 da)
  have target := old.one_buffer d pin.left pin.bx.1 da pin.station bs h.cost source
  have move := target.change_buffer an (xn.mono subset_union_right) bn
    (s.apart.symm.mono_right (pin.bx.1.trans sdiff_subset)) sep.symm ap'
    (fun z => s.no_link pin.bx.1 (Subset.refl _) z.symm)
    (fun z => s.no_link both (Subset.refl _) z.symm) (fit (U ∪ A))
  exact (buf.wait_singletons xn ua sep (fun v vT r => by
    obtain ⟨_,q⟩ := bn
    exact (old.calm pin.station q (bs q)).2 _ vT r)
    (s.no_link both (Subset.refl _))).trans move

end
end Lax715214Proofs
