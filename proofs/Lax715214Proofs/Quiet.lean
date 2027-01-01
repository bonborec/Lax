import Lax715214Proofs.Changes

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

/-- The data followed during the early phase. All fields are monotone,
except the partition which only coarsens. D may contain marks on both
sides of the cut. -/
def Stable (E L : Edges) (V X D : Vertices) (P Q : Family) :=
  restrict P D = restrict Q D ∧
  ∀ K ∈ D.powerset,
    mask E X (V \ X) (piece P K ∩ X) = mask E X (V \ X) (piece Q K ∩ X) ∧
    mask E (V \ X) X (piece P K \ X) = mask E (V \ X) X (piece Q K \ X) ∧
    labels L (piece P K ∩ X) = labels L (piece Q K ∩ X) ∧
    ((piece P K ∩ X).Nonempty ↔ (piece Q K ∩ X).Nonempty) ∧
    ∀ J ∈ D.powerset,
      color E (piece P K ∩ X) (piece P J ∩ X) = color E (piece Q K ∩ X) (piece Q J ∩ X) ∧
      (Red E (piece P K) (piece P J) ↔ Red E (piece Q K) (piece Q J))

def Quiet (E L : Edges) (V X A D : Vertices) (P Q : Family) :=
  Stable E L V X D P Q ∧
  mask E X (V \ X) (flat (hidden P X A)) = mask E X (V \ X) (flat (hidden Q X A)) ∧
  mask E (V \ X) X (flat (far P X)) = mask E (V \ X) X (flat (far Q X))

/-- Bounds for supports and for the number of nonsilent transitions. -/
def maskLimit (b : ℕ) := 2 ^ (b + 2^b)

def stableLimit (b l d : ℕ) :=
  2 ^ (2^d) + 2^d * (maskLimit b + (maskLimit b + (2^l + (2 + 2^d * (4+2)))))

def quietLimit (b l d : ℕ) :=
  stableLimit b l d + (maskLimit b + maskLimit b)

variable {H : History E V} {b d l : ℕ}

theorem Parts.arbitrary (p : Parts V P) (X : Vertices) : Parts (V ∩ X) (restrict P X) := by
  have eq : restrict P (V ∩ X) = restrict P X := by
    ext T
    simp only [mem_restrict]
    apply and_congr_right
    intro _
    apply exists_congr
    intro D
    apply and_congr_right
    intro h
    rw [← inter_assoc,inter_eq_left.mpr (p.sub h)]
  exact eq ▸ p.project (inter_subset_left (s₂ := X))

theorem restrict_changes (H : History E V) (dd : D.card ≤ d) :
    Changes (2^(2^d)) (fun i => restrict (H.part i) D) := by
  have bound : D.powerset.powerset.card ≤ 2^(2^d) := by
    rw [card_powerset,card_powerset]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) dd)
  apply changes_of_finite bound fun i => mem_powerset.mpr
    ((subset_insert _ _).trans (key_space _ _))
  intro i j ij e
  apply ((H.refines (Nat.le_succ i)).restrict D).equal
    ((H.parts i).arbitrary D) ((H.parts _).arbitrary D)
  rw [e]
  exact ((H.refines ij).restrict D).card ((H.parts _).arbitrary D) ((H.parts _).arbitrary D)

theorem Covered.outer_card (h : Covered E V b X) :
    (masks E (V \ X) X).card ≤ maskLimit b := by
  have eq : V \ (V \ X) = X := by
    ext x; simp only [mem_sdiff]; exact ⟨by tauto,fun u => ⟨h.1 u,by tauto⟩⟩
  have z := h.out.mask_card
  rwa [eq] at z

theorem palette_card : palette.card ≤ 4 := by
  unfold palette
  rw [card_powerset];decide

theorem stable_bound (H : History E V) (h : Covered E V b X) (ll : (labels L V).card ≤ l)
    (dd : D.card ≤ d) :
    Almost (stableLimit b l d) (fun i => Stable E L V X D (H.part i) (H.part (i+1))) := by
  have pd : D.powerset.card ≤ 2^d := by
    rw [card_powerset];exact Nat.pow_le_pow_right (by decide) dd
  have le (i : ℕ) (K : Vertices) : piece (H.part i) K ⊆ V :=
    flat_sub (H.parts i) (near_subset _ _)
  have pl : (labels L V).powerset.card ≤ 2^l := by
    rw [card_powerset];exact Nat.pow_le_pow_right (by decide) ll
  have inc {i j : ℕ} (a : i ≤ j) (K : Vertices) :
      piece (H.part i) K ∩ X ⊆ piece (H.part j) K ∩ X :=
    inter_subset_inter ((H.refines a).piece K) Subset.rfl
  unfold stableLimit Stable
  apply Almost.and (restrict_changes H dd)
  apply Almost.all_le pd
  intro K _
  apply Almost.and
  · exact changes_mono h.mask_card (fun i => mask_mem _ _ inter_subset_right)
      (fun a => mask_mono _ _ _ (inc a K))
  apply Almost.and
  · exact changes_mono h.outer_card (fun i => mask_mem _ _ (sdiff_subset_sdiff (le i K) Subset.rfl))
      (fun a => mask_mono _ _ _ (sdiff_subset_sdiff ((H.refines a).piece K) Subset.rfl))
  apply Almost.and
  · exact changes_mono pl
      (fun i => mem_powerset.mpr (labels_mono _ (inter_subset_left.trans (le i K))))
      (fun a => labels_mono _ (inc a K))
  apply Almost.and
  · exact almost_mono fun a z => z.mono (inc a K)
  apply Almost.all_le pd
  intro J _
  apply Almost.and
  · exact changes_mono palette_card (fun _ => mem_powerset.mpr (color_sub _ _ _))
      (fun a => color_mono _ (inc a K) (inc a J))
  exact almost_mono fun a r => r.mono ((H.refines a).piece K) ((H.refines a).piece J)

theorem quiet_bound (a : Anchors H X A) (h : Covered E V b X) (ll : (labels L V).card ≤ l)
    (dd : D.card ≤ d) :
    Almost (quietLimit b l d) (fun i => Quiet E L V X A D (H.part i) (H.part (i+1))) := by
  unfold quietLimit Quiet
  apply Almost.and (stable_bound H h ll dd)
  apply Almost.and
  · apply changes_anti h.mask_card (fun i => mask_mem _ _ (a.marked i).flat)
    intro i j ij
    rw [(a.marked i).hidden_eq,(a.marked j).hidden_eq]
    exact mask_mono _ _ _ (((H.refines ij).restrict X).far
      ((H.parts i).project h.1) ((H.parts j).project h.1) A)
  exact changes_anti h.outer_card (fun i => mask_mem _ _ (flat_far (H.parts i) _))
    (fun ij => mask_mono _ _ _ ((H.refines ij).far (H.parts _) (H.parts _) X))

end
end Lax715214Proofs
