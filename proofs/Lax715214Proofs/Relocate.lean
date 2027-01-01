import Lax715214Proofs.Carriage
import Lax715214Proofs.Simple

/-! Transplantation of a play to a fresh branch and to actual buffers. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W J X Y D T S : Vertices} {P Q L K R M N bags : Family}
    {k i j : ℕ} {g f b : Vertices → Vertices} {c : Seed} {H : History E V}

theorem Experiment.transfer (a : Experiment E S D M R k) (t : Experiment E S T M R k)
    (s : Scene H S T J bags L j) (d : D ∈ L)
    (z : Play E R k (singles D ∪ M) P)
    (size : P.card + R.card + 1 ≤ 4) :
    ∃ Q, Play E R k (singles T ∪ M) Q ∧ ∃ b, Carries E S D T M P Q b := by
  obtain ⟨_,_,u⟩ := clones_exist a.small s.slots
  have dv := ((comps_parts _ _).sub (s.members d)).trans sdiff_subset
  exact (a.wire u (s.fresh.mono_left (dv.trans subset_union_left))).transfer
    (t.wire u (s.fresh.mono_left subset_union_right)) (s.equal _ d)
    (s.hit.mono dv) (comp_conn (s.members d)).1 z size

theorem Experiment.relocate (a : Experiment E S T M R k)
    (z : Play E R k (singles T ∪ M) P) (h : Carries E S D T M Q P b)
    (p : Parts (flat N) N) (dis : Disjoint T (flat N))
    (mobile : Bij M N g) (pin : Bij R K f)
    (links : ∀ X ∈ N, ¬ Link E T X)
    (comp : ∀ X ∈ M, ∀ Y ∈ M, X ≠ Y → color E (g X) (g Y) ⊆ color E X Y)
    (rows : ∀ X ∈ R, ∀ t ∈ T, color E {t} (f X) ⊆ color E {t} X)
    (joint : ∀ X ∈ M, ∀ Y ∈ R, color E (g X) (f Y) ⊆ color E X Y) :
    ∃ B, Play E K k (singles T ∪ N) B ∧ ∃ r, Bij Q B r ∧
      (∀ X ∈ Q, ∀ A ∈ M, A ⊆ X → g A ⊆ r X) ∧
      (∀ X ∈ Q, ∀ s ∈ S, color E (X ∩ D) {s} = color E (r X ∩ T) {s}) := by
  have copy : CopyOf E E T M N R K g f := by
    refine ⟨(singles_parts _).apart a.parts a.outside,(singles_parts _).apart p dis,
      mobile,pin,fun _ _ _ _ => Iff.rfl,?_,comp,?_,joint⟩
    · intro X x Y y
      have u := singles_parts T
      rw [no_link_color (u.ne x) (p.ne (mobile.mem y)),
        no_link_color (u.ne x) (a.parts.ne y)]
      · exact fun m => a.buffers _ y (m.mono (u.sub x) (Subset.refl _))
      exact fun m => links _ (mobile.mem y) (m.mono (u.sub x) (Subset.refl _))
    intro X x Y y
    obtain ⟨_,m,rfl⟩ := mem_image.mp x
    exact rows Y y _ m
  have init := (singles_parts _).union p dis
  have u := copy.compare
  have q := z.parts a.initial
  have v := (exchange_parts a.initial init u.mobile.bij q z.refines).2
  refine ⟨_,u.play a.initial init (fun _ m => (a.pins _ m).2.2.1) z,_,v.comp h.bij,?_,?_⟩
  · intro X x A m ax
    have d := spread_in a.initial q z.refines (h.bij.mem x) (mem_union_right _ m)
      (h.homes _ x _ m ax) (recode M g)
    rw [recode_role g m] at d
    exact d
  intro X x s v
  simp only [Function.comp_apply]
  rw [spread_data a.initial init u.mobile.bij (fun _ => recode_data copy.old g)
    q z.refines (h.bij.mem x)]
  exact h.rows _ x _ v

end
end Lax715214Proofs
