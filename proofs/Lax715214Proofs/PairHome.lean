import Lax715214Proofs.Resume

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

theorem map_pair {f : Vertices → Vertices} (x : X ≠ Y) (a : A ≠ B)
    (u : f X = A) (v : f Y = B) : Bij {X,Y} {A,B} f := by
  constructor
  · intro Z z
    simp at z
    rcases z with rfl|rfl <;> simp [u,v]
  · intro Z C z c e
    simp at z c
    rcases z with rfl|rfl <;> rcases c with rfl|rfl <;> simp_all
  intro Z z
  simp at z
  rcases z with rfl|rfl
  · exact ⟨_,mem_insert_self _ _,u⟩
  exact ⟨_,by simp,v⟩

theorem pair_red (r : Red E X Y) : ∀ A ∈ ({X,Y} : Family), ∀ B ∈ ({X,Y} : Family),
    A ≠ B → Red E A B := by
  intro A a B b n
  simp at a b
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | exact r | exact r.symm | exact (n rfl).elim

theorem restrict_bij (p : Parts V P) (l : M ⊆ P) (u : D ⊆ flat M)
    (hit : ∀ X ∈ M, (X ∩ D).Nonempty) :
    Bij M (restrict P D) (fun X => X ∩ D) := by
  refine ⟨fun _ m => restrict_part (l m) (hit _ m),?_,?_⟩
  · intro X Y x y e
    obtain ⟨v,a⟩ := hit _ x
    exact p.unique (l x) (l y) (mem_inter.mp a).1 (mem_inter.mp (e ▸ a : v ∈ Y ∩ D)).1
  intro X x
  obtain ⟨⟨v,a⟩,Y,y,rfl⟩ := mem_restrict.mp x
  obtain ⟨Z,z,m⟩ := mem_flat.mp (u (mem_inter.mp a).2)
  exact ⟨Y,p.unique (l z) y m (mem_inter.mp a).1 ▸ z,rfl⟩

theorem nonred_shrink (h : ¬ Red E A B) (x : X.Nonempty) (y : Y.Nonempty)
    (a : X ⊆ A) (b : Y ⊆ B) : color E A B ⊆ color E X Y := by
  obtain ⟨_,u⟩ := x
  obtain ⟨_,v⟩ := y
  rw [nonred_color h (a u) (b v)]
  exact singleton_subset_iff.mpr (ink_mem E u v)

theorem PairSite.home (h : PairSite H (V \ S) D i j X Y R A B U)
    (s : Scene H S T J bags L j) (d : D ∈ L)
    (cost : k = 1 ∨ k = 2) (low : k = 1 → ¬ Only E (H.part j) U A) :
    ∃ Q g, Play E {U} k (singles T ∪ {A,B}) Q ∧ Bij {A,B} Q g ∧
      ∀ Z ∈ ({A,B} : Family), Z ⊆ g Z ∧
        ∀ v ∈ S, color E (g Z ∩ T) {v} ⊆ color E Z {v} := by
  let F := D ∪ flat {X,Y}
  have x : X ⊆ F := by unfold F; rw [flat_pair]; exact subset_union_left.trans subset_union_right
  have y : Y ⊆ F := by unfold F; rw [flat_pair]; exact subset_union_right.trans subset_union_right
  have p := H.parts i
  have q := H.parts j
  have hit : ∀ Z ∈ ({A,B} : Family), (Z ∩ F).Nonempty := by
    intro Z z
    simp at z
    rcases z with rfl|rfl
    · obtain ⟨_,m⟩ := p.ne h.start.left
      exact ⟨_,mem_inter.mpr ⟨h.xa m,x m⟩⟩
    obtain ⟨_,m⟩ := p.ne h.start.right
    exact ⟨_,mem_inter.mpr ⟨h.yb m,y m⟩⟩
  have bij := restrict_bij q h.stop.pair (by rw [flat_pair]; exact h.mobile : F ⊆ flat {A,B}) hit
  obtain ⟨legal,z⟩ := h.test s d cost low
  have rs := ((s.early h.le).part_cases h.start.station).resolve_right h.start.out
  obtain ⟨src,dst⟩ := s.experiments d h.le h.start.pair h.start.sub h.dis
    (singleton_subset_iff.mpr h.start.station) (by simpa [flat] using rs) cost
    (by simp [card_pair h.start.ne]) (by simp) legal
  obtain ⟨_,play,b,c⟩ := src.transfer dst s d z (by
    change (restrict (H.part j) F).card + _ + _ ≤ _
    rw [← bij.card,card_pair h.stop.ne,card_singleton])
  let f := fun Z => if Z = X then A else B
  have fx : f X = A := if_pos rfl
  have fy : f Y = B := if_neg h.start.ne.symm
  have mob := map_pair h.start.ne h.stop.ne fx fy
  have pin : Bij {R} {U} (fun _ => U) := by
    exact ⟨fun _ _ => mem_singleton_self _,fun _ _ a b _ =>
      (mem_singleton.mp a).trans (mem_singleton.mp b).symm,
      fun _ a => ⟨_,mem_singleton_self _,(mem_singleton.mp a).symm⟩⟩
  obtain ⟨N,run,r,rb,homes,rows⟩ := dst.relocate play c (q.of_sub h.stop.pair)
    (s.apart.symm.mono_right (flat_sub q h.stop.pair)) mob pin
    (fun _ a e => s.no_link ((q.of_sub h.stop.pair).sub a |>.trans h.stop.sub)
      (Subset.refl _) e.symm)
    (by
      intro G g Z m n
      rw [(pair_red (mem_redSet.mp h.start.edge).2.2 _ g _ m n).full]
      exact color_sub _ _ _)
    (by
      intro G g t m
      obtain rfl := mem_singleton.mp g
      obtain ⟨_,u⟩ := p.ne h.start.station
      rw [color_comm,color_comm E {t} G]
      exact nonred_shrink ((s.calm h.stop.station (h.st u) (rs u)).2 _ m)
        (p.ne h.start.station) (singleton_nonempty _) h.st (Subset.refl _))
    (by
      intro G g Z m
      obtain rfl := mem_singleton.mp m
      simp at g
      rcases g with rfl|rfl
      · rw [(mem_redSet.mp h.start.pin).2.2.full]
        exact color_sub _ _ _
      rw [fy,color_comm,color_comm E G Z]
      exact nonred_shrink (h.stop.hom h.only) (p.ne h.start.station) (p.ne h.start.right) h.st h.yb)
  refine ⟨N,_,run,rb.comp bij,?_⟩
  intro Z m
  constructor
  · have u := homes _ (bij.mem m)
    simp at m
    rcases m with rfl|rfl
    · exact fx ▸ u X (by simp) (subset_inter h.xa x)
    exact fy ▸ u Y (by simp) (subset_inter h.yb y)
  intro v a
  change color E (r (Z ∩ F) ∩ T) _ ⊆ _
  rw [← rows _ (bij.mem m) _ a]
  exact color_mono _ (inter_subset_left.trans inter_subset_left) (Subset.refl _)

end
end Lax715214Proofs
