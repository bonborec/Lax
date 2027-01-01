import Lax715214Proofs.Quiet

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

theorem Stable.keys (s : Stable E L V X D P Q) (ad : A ⊆ D) :
    restrict P A = restrict Q A := by
  rw [← restrict_restrict _ ad,s.1,restrict_restrict _ ad]

theorem Stable.red (s : Stable E L V X D P Q) (a : K ⊆ D) (b : B ⊆ D) :
    Red E (piece P K) (piece P B) ↔ Red E (piece Q K) (piece Q B) :=
  ((s.2 K (mem_powerset.mpr a)).2.2.2.2 B (mem_powerset.mpr b)).2

theorem Stable.meet (s : Stable E L V X D P Q) (a : K ⊆ D) :
    (piece P K ∩ X).Nonempty ↔ (piece Q K ∩ X).Nonempty :=
  (s.2 K (mem_powerset.mpr a)).2.2.2.1

theorem tab_congr {α : Type} [DecidableEq α] {S : Finset α} {f g : α → Vertices}
    (h : ∀ a ∈ S, f a = g a) : tab S f = tab S g :=
  image_congr (fun _ m => Prod.ext rfl (h _ m))

theorem Quiet.record_eq {c d : Vertices → ℕ} (s : Quiet E L V X A D P Q) (ad : A ⊆ D)
    (credit : ∀ K ∈ insert ∅ (restrict P A), c K = d K) :
    record E L V X A P c = record E L V X A Q d := by
  have good (K) (k : K ∈ insert ∅ (restrict P A)) :=
    s.1.2 K (mem_powerset.mpr ((mem_powerset.mp (key_space _ _ k)).trans ad))
  simp only [record,← s.1.keys ad,Frame.mk.injEq]
  exact ⟨trivial,tab_congr (fun _ k => (good _ k).1),tab_congr (fun _ k => (good _ k).2.1),
    tab_congr (fun _ k => (good _ k).2.2.1),
    tab_congr (fun _ k => ((good _ (mem_product.mp k).1).2.2.2.2 _
      (mem_powerset.mpr ((mem_powerset.mp (key_space _ _ (mem_product.mp k).2)).trans ad))).1),
    tab_congr (fun _ k => congrArg range (credit _ k)),s.2.1,s.2.2⟩

theorem visible_red (p : Parts V P) (k : K ∈ restrict P A) (E : Edges) :
    (redSet E (near P A) (piece P K)).card =
    ((restrict P A).filter fun J => J ≠ K ∧ Red E (piece P K) (piece P J)).card := by
  rw [card_keys p (Eq.refl (restrict P A))]
  congr 1
  ext T
  simp only [mem_redSet,mem_filter]
  apply and_congr_right
  intro t
  rw [p.piece_key t]
  have a := p.key_piece k
  exact and_congr_left fun _ => by simp only [ne_eq,← p.key_inj t a.1,a.2]

theorem Stable.visible (s : Stable E L V X D P Q) (ad : A ⊆ D)
    (p : Parts V P) (q : Parts V Q) (k : K ∈ restrict P A) :
    (redSet E (near P A) (piece P K)).card = (redSet E (near Q A) (piece Q K)).card := by
  have kd : K ⊆ D := (mem_powerset.mp (key_space _ _ (mem_insert_of_mem k))).trans ad
  rw [visible_red p k,visible_red q (s.keys ad ▸ k : K ∈ restrict Q A),s.keys ad]
  congr 1
  apply filter_congr
  intro J j
  exact and_congr_right fun _ => s.red kd
    ((mem_powerset.mp (key_space _ _ (mem_insert_of_mem j))).trans ad)

theorem exterior_red (p : Parts V P) (k : (piece P K ∩ X).Nonempty)
    (bound : redSet E (far P X) (piece P K) ⊆ near P D) :
    (redSet E (far P X) (piece P K)).card =
      ((restrict P D).filter (fun J => ¬(piece P J ∩ X).Nonempty ∧
        Red E (piece P K) (piece P J))).card := by
  rw [card_keys p (Eq.refl (restrict P D))]
  congr 1
  ext T
  rw [mem_filter]
  constructor
  · intro r
    have t := bound r
    obtain ⟨m,_,e⟩ := mem_redSet.mp r
    exact ⟨t,by rw [p.piece_key t]; exact ⟨fun h =>
      not_disjoint_iff_nonempty_inter.mpr h (mem_far.mp m).2,e⟩⟩
  rintro ⟨t,h⟩
  rw [p.piece_key t] at h
  exact mem_redSet.mpr ⟨mem_far.mpr ⟨(mem_near.mp t).1,
    by_contra fun u => h.1 (not_disjoint_iff_nonempty_inter.mp u)⟩,
    fun eq => h.1 (eq.symm ▸ k),h.2⟩

theorem Stable.exterior (s : Stable E L V X D P Q) (kd : K ⊆ D)
    (p : Parts V P) (q : Parts V Q) (k : (piece P K ∩ X).Nonempty)
    (a : redSet E (far P X) (piece P K) ⊆ near P D)
    (b : redSet E (far Q X) (piece Q K) ⊆ near Q D) :
    (redSet E (far P X) (piece P K)).card = (redSet E (far Q X) (piece Q K)).card := by
  rw [exterior_red p k a,exterior_red q ((s.meet kd).mp k) b,s.1]
  congr 1
  apply filter_congr
  intro J j
  have jd := mem_powerset.mp (key_space _ _ (mem_insert_of_mem j))
  exact and_congr (not_congr (s.meet jd)) (s.red kd jd)

end
end Lax715214Proofs
