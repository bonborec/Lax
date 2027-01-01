import Lax715214Proofs.Prep

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J : Vertices} {P Q L K R M bags : Family}
    {k i j : ℕ} {H : History E V}

theorem component_clear (d : D ∈ comps E W) (x : X ⊆ W) (n : Disjoint D X) : ¬ Link E D X := by
  rintro ⟨_,u,_,v,e⟩
  exact disjoint_right.mp n v (comp_step d u (x v) e)

theorem Scene.dv (s : Scene H S T J bags L j) (d : D ∈ L) : D ⊆ V \ S :=
  (comps_parts _ _).sub (s.members d)

theorem Scene.experiments (s : Scene H S T J bags L j) (d : D ∈ L)
    (l : i ≤ j) (m : M ⊆ H.part i) (mw : flat M ⊆ V \ S)
    (dis : Disjoint D (flat M)) (r : R ⊆ H.part i) (rs : flat R ⊆ S)
    (cost : k = 1 ∨ k = 2) (sm : M.card ≤ 2) (sr : R.card ≤ 2)
    (z : Legal E R k M) :
    Experiment E S D M R k ∧ Experiment E S T M R k := by
  have p := H.parts i
  have pm := p.of_sub m
  have pr := p.of_sub r
  have ms := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ flat M → x ∈ S → False from
    fun _ h => (mem_sdiff.mp (mw h)).2)
  have mr := pm.apart pr (ms.mono_right rs)
  have old := s.early l
  have aux {G} (a : Disjoint G S) (c : Calm E S G (H.part i)) (b : Disjoint G (flat M))
      (h : ∀ X ∈ M, ¬ Link E G X) : Experiment E S G M R k := by
    refine ⟨pm,b,mr,h,?_,sm,sr,cost,z⟩
    intro X x
    obtain ⟨v,u⟩ := pr.ne x
    have vs := rs (pr.sub x u)
    exact ⟨pr.ne x,(pr.sub x).trans rs,fun g => (mem_union.mp (g u)).elim
      (disjoint_right.mp a vs) (disjoint_right.mp ms vs),(c (r x) u vs).2⟩
  refine ⟨aux (disjoint_sdiff_self_left.mono_left (s.dv d)) (old.calm.change (s.support d))
    dis (fun _ x => component_clear (s.members d) ((pm.sub x).trans mw)
      (dis.mono_right (pm.sub x))),?_⟩
  exact aux (s.apart.symm.mono_right s.sv) old.calm
    (s.apart.symm.mono_right (mw.trans sdiff_subset))
    (fun _ x a => old.no_link ((pm.sub x).trans mw) (Subset.refl _) a.symm)

theorem Corridor.pair (h : Corridor E W P X Y U) : ({X,Y} : Family) ⊆ P :=
  insert_subset h.left (singleton_subset_iff.mpr h.right)

theorem Corridor.sub (h : Corridor E W P X Y U) : flat {X,Y} ⊆ W := by
  simpa [flat] using union_subset h.bx.1 h.by'.1

theorem Corridor.play (h : Corridor E W P X Y U) (w : Width E P) (no : ¬ Red E U Y) :
    Legal E {U} 1 {X,Y} := by
  constructor
  · intro Z z
    apply le_trans _ (w (h.pair z))
    exact card_le_card (filter_subset_filter _ (union_subset h.pair (singleton_subset_iff.mpr h.station)))
  intro Z z
  obtain rfl := mem_singleton.mp z
  apply le_trans _ (card_singleton X).le
  apply card_le_card
  intro B b
  obtain ⟨m,_,r⟩ := mem_redSet.mp b
  exact mem_singleton.mpr ((mem_insert.mp m).resolve_right (fun k => no (mem_singleton.mp k ▸ r)))

theorem Corridor.hom (h : Corridor E W P X Y U) (o : Only E P Y X) : ¬ Red E U Y :=
  fun r => h.xs.symm (o (mem_redSet.mpr ⟨h.station,h.ys.symm,r.symm⟩))

end
end Lax715214Proofs
