import Lax715214Proofs.Carried

/-! Identifying corresponding mobile outputs, including every buffer
in its original role and the row colors of the data vertices. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

structure Carries (E : Edges) (S D T : Vertices) (M P Q : Family) (b : Vertices → Vertices) :
    Prop where
  bij : Bij P Q b
  homes : ∀ X ∈ P, ∀ A ∈ M, A ⊆ X → A ⊆ b X
  rows : ∀ X ∈ P, ∀ s ∈ S, color E (X ∩ D) {s} = color E (b X ∩ T) {s}

variable {E : Edges} {V W J X Y D T S : Vertices} {P Q L K R M N bags : Family}
    {k : ℕ} {g f b : Vertices → Vertices} {c : Seed}

theorem Wired.recover (h : Wired E S D J M R k g c) (u : Wired E S T J M R k g c)
    (p : Parts (mobileSet D M g) P)
    (z : Reach (trial E T c) (startAt T c) Q)
    (m : Matched E S D T c (P ∪ fixed R g) Q b) :
    ∃ B, Play (trial E T c) (R.image g) k (singles T ∪ M.image g) B ∧
      Carries E S D T (M.image g) P B b := by
  have q := z.parts u.dparts
  have fixed_eq (X) (x : X ∈ fixed R g) :=
    m.fix q h.dc (mem_union_right P x) (h.part.sub (h.fixedSub x))
  have stay : fixed R g ⊆ Q := by
    intro X x
    exact fixed_eq X x ▸ m.bij.mem (mem_union_right P x)
  have w := u.unplug z stay
  have r := w.parts u.mobileParts
  have bij := m.bij
  rw [u.split] at q
  rw [q.remove u.fixedParts u.fixedDis stay] at bij
  refine ⟨_,w,bij.cancel fixed_eq (p.apart h.fixedParts h.fixedDis)
    (r.apart u.fixedParts u.fixedDis),?_,fun _ x _ s => m.row (mem_union_left _ x) s⟩
  intro X x A a l v y
  have t := mem_inter.mpr ⟨l y,h.part.sub (h.mobileSub a) y⟩
  rw [m.aux (mem_union_left _ x)] at t
  exact (mem_inter.mp t).1

theorem Wired.transfer (h : Wired E S D J M R k g c) (u : Wired E S T J M R k g c)
    (eq : profile E S J D bags = profile E S J T bags) (hit : Hits E D bags)
    (ne : D.Nonempty) (z : Play E R k (singles D ∪ M) P)
    (size : P.card + R.card + 1 ≤ 4) :
    ∃ Q, Play E R k (singles T ∪ M) Q ∧ ∃ b, Carries E S D T M P Q b := by
  let a := recode M g
  let A := singles D ∪ M
  have path := h.encode_play z
  have le : (exchange A a P ∪ fixed R g).card ≤ 4 := by
    apply (card_union_le _ _).trans
    have r : (fixed R g).card ≤ R.card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
    exact (Nat.add_le_add card_image_le r).trans (by omega)
  obtain ⟨U,run,b,m⟩ := replacement eq hit ne h.fresh h.mem h.init u.dparts path le
  have p := z.parts h.exp.initial
  have ca := h.encode.compare.mobile.bij
  obtain ⟨w,r⟩ := exchange_parts h.exp.initial h.mobileParts ca p z.refines
  obtain ⟨B,play,e⟩ := h.recover u w run m
  obtain ⟨f,inv,copy⟩ := u.decode
  have next := copy.compare.play u.mobileParts u.exp.initial
    (fun _ x => u.outside (mem_insert_of_mem x)) play
  have q := play.parts u.mobileParts
  have cb := copy.compare.mobile.bij
  have y := (exchange_parts u.mobileParts u.exp.initial cb q play.refines).2
  refine ⟨_,next,_,y.comp (e.bij.comp r),?_,?_⟩
  · intro X x Y v l
    have d := spread_in h.exp.initial p z.refines x (mem_union_right _ v) l a
    change recode M g Y ⊆ _ at d
    rw [recode_role g v] at d
    have o := e.homes _ (r.mem x) _ (mem_image_of_mem _ v) d
    have j := spread_in u.mobileParts q play.refines (e.bij.mem (r.mem x))
      (mem_union_right _ (mem_image_of_mem _ v)) o (recode (M.image g) f)
    rw [recode_role f (mem_image_of_mem _ v),inv _ (role_left R v)] at j
    exact j
  intro X x s v
  have l := e.rows _ (r.mem x) s v
  rw [spread_data h.exp.initial h.mobileParts ca (fun _ => recode_data h.encode.old g)
    p z.refines x] at l
  simp only [Function.comp_apply]
  rw [spread_data u.mobileParts u.exp.initial cb (fun _ => recode_data copy.old f)
    q play.refines (e.bij.mem (r.mem x))]
  exact l

end
end Lax715214Proofs
