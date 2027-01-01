import Lax715214Proofs.WindowCut

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

theorem remove_inter (av : A ⊆ V) : A ∩ (V \ X) = A \ X := by
  ext v
  simp only [mem_inter,mem_sdiff]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,av h.1,h.2⟩⟩

theorem cut_budget (a : A ∈ P) (kept : B ⊆ V \ D)
    (l : (redSet E (P \ {A}) B).card + k ≤ 2) (p : Parts V P) :
    (redSet E (restrict P (V \ D) \ {A \ D}) B).card + k ≤ 2 := by
  apply le_trans _ l
  apply Nat.add_le_add_right
  apply card_le_card_of_surjOn (fun Z => Z ∩ (V \ D))
  intro Z z
  obtain ⟨m,n,r⟩ := mem_redSet.mp z
  obtain ⟨u,v⟩ := mem_sdiff.mp m
  obtain ⟨_,Y,y,rfl⟩ := mem_restrict.mp u
  have e : Y ≠ A := fun e => v (mem_singleton.mpr
    ((congrArg (· ∩ (V \ D)) e).trans (remove_inter (p.sub a))))
  exact ⟨Y,mem_redSet.mpr ⟨mem_sdiff.mpr ⟨y,fun m => e (mem_singleton.mp m)⟩,
    fun eq => n ((congrArg (· ∩ (V \ D)) eq).trans (inter_eq_left.mpr kept)),r.mono (Subset.refl _) inter_subset_left⟩,rfl⟩

variable {G : ℕ → Vertices} {a t b : ℕ} {free : ℕ → Prop}

theorem cut_hom (s : Scene H S T J bags L j)
    (band : Band H S C G a b) (w : Window E (V \ S) G K free a t b)
    (bj : b ≤ j)
    (u : Y ∈ restrict (H.part t) (V \ removed E (V \ S) (G t)))
    (n : Y ≠ G t \ removed E (V \ S) (G t)) (nb : Y ≠ varying E S C) :
    ¬ Red E Y (G t \ removed E (V \ S) (G t)) := by
  have pt := band.pin t w.start w.stop
  obtain ⟨_,M,m,hy⟩ := mem_restrict.mp u
  have ne : M ≠ G t := fun e => n (hy.symm.trans
    ((congrArg (· ∩ (V \ removed E (V \ S) (G t))) e).trans (remove_inter ((H.parts t).sub pt.left))))
  rcases (s.early (w.stop.trans bj)).part_cases m with sub|sub
  · have eq : M = Y := (inter_eq_left.mpr (diff_sub (sub.trans s.sv)
      (disjoint_sdiff_self_left.mono_left removed_sub |>.mono_right sub).symm)).symm.trans hy
    have d := (H.parts t).disj m pt.station (fun e => nb (eq.symm.trans e))
    intro r
    have h := complete_rect (E := E) (Y := G t \ removed E (V \ S) (G t))
      (fun v (vv : v ∈ Y) y yy => (band.full t w.start w.stop y (mem_sdiff.mp yy).1
        v (sub (eq.symm ▸ vv)) (disjoint_left.mp d (eq.symm ▸ vv))).symm)
    exact (by simpa using h r.1 : False)
  exact fun r => window_clear pt.bx.1 (hy ▸ inter_subset_left.trans sub)
    (((H.parts t).disj pt.left m ne.symm).mono_right (hy ▸ inter_subset_left)) (red_iff.mp r.symm).2

end
end Lax715214Proofs
