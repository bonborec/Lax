import Lax715214Proofs.WindowWait

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

theorem Scene.window_insert {G : ℕ → Vertices} {a t b : ℕ}
    (s : Scene H S T J bags L j)
    (band : Band H S C G a b)
    (w : Window E (V \ S) G K (SpareAt H G (varying E S C)) a t b)
    (bj : b ≤ j) (sub : K ⊆ L) (c : C ∈ L) (f : Follows H G) (held : C ⊆ G a) :
    Accept E (V ∪ T) := by
  let B := varying E S C
  let U := removed E (V \ S) (G t)
  let A := G t \ U
  let V' := V \ U
  let P' := restrict (H.part t) V'
  let k := if SpareAt H G B t then 2 else 1
  have int : Interval H (V \ S) B G a b k := by
    refine ⟨f,w.start.trans w.stop,band.pin,?_⟩
    rcases w.slots with m|m
    · exact .inl ⟨if_pos m.2,m.1⟩
    exact .inr ⟨if_neg (m t w.start w.stop),m⟩
  have run := s.window_play w bj sub int
  have pt := band.pin t w.start w.stop
  have pa := H.parts t
  have cs : C ⊆ A := held.trans (diff_sub (f.2 w.start) w.removed.1.symm)
  have an := (comp_conn (s.members c)).1.mono cs
  have red : Red E A B := by
    obtain ⟨v,u⟩ := pa.ne pt.station
    exact (mem_varying.mp u).2.mono cs (singleton_subset_iff.mpr u)
  have aP : A ∈ P' := by
    have e := remove_inter (X := U) (pa.sub pt.left)
    change G t \ U ∈ restrict (H.part t) (V \ U)
    exact e ▸ restrict_part pt.left (e.symm ▸ an)
  have apart : Disjoint V' (T ∪ U) := disjoint_union_right.mpr
    ⟨s.apart.mono_left sdiff_subset,disjoint_sdiff_self_left⟩
  have eq : V' ∪ (T ∪ U) = V ∪ T := by
    unfold V'
    rw [union_comm T U,← union_assoc,sdiff_union_of_subset (removed_sub.trans sdiff_subset)]
  have wait := s.wait_cut band w bj int
  rw [← eq] at wait ⊢
  obtain ⟨Q,z,l⟩ := (s.early (w.stop.trans bj)).tail
  have tail : Finish E P' := ⟨_,z.project pa V', (restrict_card_le _ _).trans l⟩
  have out (Y : Vertices) := uniform_fit (Y := Y) s band w bj f (Z := T ∪ (U ∪ A)) (by rw [union_assoc]) an red c
  apply resume_play (pa.project sdiff_subset) apart ((H.width t).restrict V')
    (singleton_subset_iff.mpr aP) wait tail run
    (singleton_bij (fun _ => T ∪ (U ∪ A)) rfl) (fun _ m => mem_singleton.mp m ▸
      subset_union_right.trans subset_union_right)
  · intro X x Y y
    obtain rfl := mem_singleton.mp x
    exact out Y (mem_sdiff.mp y).1 (fun e => (mem_sdiff.mp y).2 (mem_singleton.mpr e))
  · intro X x Y y n
    exact (n ((mem_singleton.mp x).trans (mem_singleton.mp y).symm)).elim
  · intro X x
    obtain rfl := mem_singleton.mp x
    apply cut_budget pt.left (diff_sub ((varying_sub _ _ _).trans s.sv)
      (disjoint_sdiff_self_left.mono_left removed_sub |>.mono_right (varying_sub E S C)).symm) _ pa
    exact spare_budget (H.width t) pt.station pt.pinned (mem_singleton_self _) int.cost (by unfold k; split <;> simp_all [SpareAt,B])
  intro Y y no X x
  obtain rfl := mem_singleton.mp x
  exact cut_hom s band w bj (mem_sdiff.mp y).1
    (fun e => (mem_sdiff.mp y).2 (mem_singleton.mpr e)) (fun e => no (mem_singleton.mpr e))

theorem bulk_insertion : BulkInsertion := by
  intro E V S T J bags L H j s q
  obtain ⟨i,A,X,C,K,g,P,f,eq,_,z⟩ := q
  rcases z with z|⟨a,t,b,ia,bj,band,w⟩
  · exact s.at_once g f eq z
  exact s.window_insert band w bj g.donors g.early f (g.held.trans (eq ▸ f.2 ia))

end
end Lax715214Proofs
