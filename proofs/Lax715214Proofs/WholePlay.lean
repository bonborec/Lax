import Lax715214Proofs.ManyPins

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

theorem restrict_all (p : Parts V P) (a : A ∈ P) (l : D ⊆ A) (d : D.Nonempty) :
    restrict P D = {D} := by
  ext X
  rw [mem_singleton]
  constructor
  · intro x
    obtain ⟨⟨_,u⟩,Y,y,rfl⟩ := mem_restrict.mp x
    rw [p.unique y a (mem_inter.mp u).1 (l (mem_inter.mp u).2),inter_eq_right.mpr l]
  rintro rfl
  exact mem_restrict.mpr ⟨d,_,a,inter_eq_right.mpr l⟩

theorem near_one (w : Width E P) (x : X ∈ P) (a : A ∈ redSet E P X)
    (d : Disjoint D A) : (near (redSet E P X) D).card ≤ 1 := by
  have sub : near (redSet E P X) D ⊆ (redSet E P X).erase A := by
    intro Z z
    obtain ⟨b,_,u⟩ := mem_near.mp z
    exact mem_erase.mpr ⟨fun e => disjoint_left.mp d (mem_inter.mp u).2 (e ▸ (mem_inter.mp u).1),b⟩
  apply (card_le_card sub).trans
  rw [card_erase_of_mem a]
  have := w x
  omega

variable {F : Family} {G : ℕ → Vertices} {r : ℕ}

theorem Scene.whole_play (s : Scene H S T J bags L r) (c : C ∈ L) (d : D ∈ L)
    (f : Follows H G) (held : C ⊆ G i) (ir : i ≤ r)
    (avoid : ∀ Z ∈ bufferZone E (H.part i) (G i), Disjoint D Z)
    (dis : Disjoint D (G r)) (a : A ∈ H.part r) (l : D ⊆ A)
    (pins : M ⊆ H.part r) (ps : flat M ⊆ varying E S C) :
    Play E M 1 (singles D) {D} := by
  have dv := s.dv d
  have walk : Play E M 1 (restrict (H.part 0) D) (restrict (H.part r) D) := by
    apply H.walk (Nat.zero_le _)
    intro t _ tr
    apply many_pins (H.parts t) (H.parts r) (H.refines tr) (H.width t) dv
      (s.calm.change (s.support d)) pins (ps.trans (varying_sub _ _ _))
    intro B b v m
    obtain ⟨vs,red⟩ := mem_varying.mp (ps ((H.parts r).of_sub pins |>.sub b m))
    have vv := s.sv vs
    have pin (u) (iu : i ≤ u) (ur : u ≤ r) : block (H.part u) v ∈ redSet E (H.part u) (G u) := by
      have sub := held.trans (f.2 iu)
      refine mem_redSet.mpr ⟨(H.parts u).has vv,?_,red.mono sub
        (singleton_subset_iff.mpr ((H.parts u).mem vv))⟩
      intro e
      have z := (s.calm.change (s.support c)).earlier (H.refines
        (show u ≤ r from by omega))
      obtain ⟨_,k⟩ := (comp_conn (s.members c)).1
      exact (mem_sdiff.mp (s.dv c k)).2 ((z (f.1 _) (e ▸ (H.parts u).mem vv) vs).1 (sub k))
    rcases le_total i t with it|ti
    · have h := mem_redSet.mp (pin t it tr)
      exact near_one (H.width t) h.1 (mem_redSet.mpr ⟨f.1 _,h.2.1.symm,h.2.2.symm⟩)
        (dis.mono_right (f.2 tr))
    suffices near (redSet E (H.part t) (block (H.part t) v)) D = ∅ by simp [this]
    apply eq_empty_of_forall_notMem
    intro Y y
    obtain ⟨g,_,u⟩ := mem_near.mp y
    obtain ⟨h,_,z⟩ := mem_redSet.mp g
    obtain ⟨Z,bz,yz⟩ := H.refines ti h
    have lz := yz (mem_inter.mp u).1
    have dz := (mem_inter.mp u).2
    have ne : Z ≠ block (H.part i) v := by
      intro e
      exact (mem_sdiff.mp (dv dz)).2
        (((s.early ir).calm ((H.parts i).has vv) ((H.parts i).mem vv) vs).1 (e ▸ lz))
    exact disjoint_left.mp (avoid Z (mem_insert_of_mem (mem_biUnion.mpr
      ⟨_,pin i le_rfl ir,mem_redSet.mpr ⟨bz,ne,z.mono
        ((H.refines ti).block (H.parts t) (H.parts i) vv) yz⟩⟩))) dz lz
  rwa [H.init,restrict_singles (dv.trans sdiff_subset),
    restrict_all (H.parts r) a l (comp_conn (s.members d)).1] at walk

end
end Lax715214Proofs
