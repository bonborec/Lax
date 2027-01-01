import Lax715214Proofs.TrialsAt

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

theorem flat_pair (X Y : Vertices) : flat {X,Y} = X ∪ Y := by simp [flat]

namespace PairSite
variable (h : PairSite H (V \ S) D i j X Y R A B U)
include h

theorem mobile : D ∪ flat {X,Y} ⊆ A ∪ B := by
  rw [flat_pair]
  exact union_subset h.cover (union_subset_union h.xa h.yb)

theorem one (no : ¬ Only E (H.part j) U A) {t : ℕ} (a : i ≤ t) (b : t ≤ j) :
    (redSet E (restrict (H.part t) (D ∪ flat {X,Y})) R).card ≤ 1 := by
  obtain ⟨C,c,xc⟩ := H.refines a h.start.left
  apply le_trans _ (card_singleton (C ∩ (D ∪ flat {X,Y}))).le
  apply card_le_card
  intro F f
  obtain ⟨m,_,r⟩ := mem_redSet.mp f
  obtain ⟨⟨v,u⟩,Z,z,rfl⟩ := mem_restrict.mp m
  have vz := (mem_inter.mp u).1
  obtain ⟨G,g,zg⟩ := H.refines b z
  have nb : G ≠ B := by
    rintro rfl
    exact h.stop.hom h.only (r.mono h.st (inter_subset_left.trans zg))
  have va : v ∈ A := (mem_union.mp (h.mobile (mem_inter.mp u).2)).resolve_right
    (fun p => nb ((H.parts j).unique g h.stop.right (zg vz) p))
  suffices Z = C by rw [this]; exact mem_singleton_self _
  rcases b.eq_or_lt with e|l
  · subst t
    obtain ⟨_,x⟩ := (H.parts i).ne h.start.left
    exact ((H.parts j).unique z h.stop.left vz va).trans
      ((H.parts j).unique h.stop.left c (h.xa x) (xc x))
  have w := (mem_union.mp (mem_inter.mp u).2).resolve_left fun d =>
    h.allowance.resolve_left no t l Z z ⟨_,mem_inter.mpr ⟨d,vz⟩⟩
      (r.mono (Subset.refl _) inter_subset_left)
  rw [flat_pair] at w
  exact (H.parts t).unique z c vz (xc ((mem_union.mp w).resolve_right
    (fun y => nb ((H.parts j).unique g h.stop.right (zg vz) (h.yb y)))))

theorem dis : Disjoint D (flat {X,Y}) := by
  rw [flat_pair]
  exact disjoint_union_right.mpr ⟨h.dx,h.dy⟩

theorem test (s : Scene H S T J bags L j) (d : D ∈ L)
    (cost : k = 1 ∨ k = 2) (low : k = 1 → ¬ Only E (H.part j) U A) :
    Legal E {R} k {X,Y} ∧ Play E {R} k (singles D ∪ {X,Y})
      (restrict (H.part j) (D ∪ flat {X,Y})) := by
  have z := (h.start.play (H.width i) (fun r => h.stop.hom h.only (r.mono h.st h.yb))).more
    (show 1 ≤ k by omega)
  refine ⟨z,?_⟩
  have dv := (s.dv d).trans sdiff_subset
  have prep := H.prepare (R := {R}) dv (i := i) (fun Z m n _ v =>
    mem_singleton.mp v ▸ h.clean Z m n)
  have st := prep_buffers H dv h.start.pair h.dis
    (fun _ x => component_clear (s.members d)
      (((H.parts i).of_sub h.start.pair).sub x |>.trans h.start.sub)
      (h.dis.mono_right (((H.parts i).of_sub h.start.pair).sub x))) prep z
  rw [zero_add] at st
  apply st.trans
  apply H.walk h.le
  intro t a b
  obtain ⟨F,f,rf⟩ := H.refines a h.start.station
  have fs := ((s.early b).part_cases f).resolve_right (fun l => h.start.out (rf.trans l))
  have disj := disjoint_sdiff_self_right.mono fs
    (union_subset (s.dv d) h.start.sub)
  rcases cost with rfl|rfl
  · exact projection_legal (H.parts t) (H.width t) f rf disj (h.one (low rfl) a b)
  exact projection_two (H.parts t) (H.width t) f rf disj

end PairSite
end
end Lax715214Proofs
