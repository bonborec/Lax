import Lax715214Proofs.CanProfile

/-! A uniform bound on the number of profiles for a fixed boundary. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def profilePool (S J : Vertices) : Finset Profile :=
  S.powerset.powerset ×ˢ (seeds S J ×ˢ stampPool (markSpace S J)).powerset

def profileBound (k m : ℕ) :=
  (range k).powerset.powerset.card *
    (seeds (range k) (range m) ×ˢ stampPool (range (m + k * 2 + 1))).powerset.card

variable {E : Edges} {S J D T U : Vertices} {bags : Family} {k m : ℕ}

theorem stampPool_mono (h : T ⊆ U) : stampPool T ⊆ stampPool U := by
  unfold stampPool
  exact product_subset_product (Subset.refl _) (product_subset_product
    (powerset_mono.mpr (product_subset_product (Subset.refl _) (powerset_mono.mpr h))) (Subset.refl _))

theorem markSpace_mono (S : Vertices) (h : T ⊆ J) : markSpace S T ⊆ markSpace S J :=
  insert_subset_insert 2 (union_subset_union (image_mono _ h) (Subset.refl _))

theorem profile_mem (E : Edges) (S J D : Vertices) (bags : Family) :
    profile E S J D bags ∈ profilePool S J := by
  apply mem_product.mpr
  constructor
  · apply mem_powerset.mpr
    intro X h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (filter_subset _ _)
  apply mem_powerset.mpr
  rintro ⟨c,d⟩ h
  obtain ⟨s,a⟩ := profile_iff.mp h
  exact mem_product.mpr ⟨s,stampPool_mono (markSpace_mono S (mem_seeds.mp s).1)
    (mem_filter.mp a).2⟩

theorem profilePool_le (h : S.card ≤ k) (l : J.card ≤ m) :
    (profilePool S J).card ≤ profileBound k m := by
  have t : (markSpace S J).card ≤ m + k * 2 + 1 := by
    unfold markSpace
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans l) (card_image_le.trans ?_))) _)
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ h
  simp only [profilePool,profileBound,seeds,stampPool,card_product,card_powerset,card_range]
  generalize 4 = r, palette.card = z
  repeat' first | assumption | exact le_rfl | apply Nat.mul_le_mul | apply Nat.pow_le_pow_right (by decide)

variable {I : Type} {C : Context I} {a b : I → ℕ}

theorem Can.profileBoundCalc (ca : Can C a) (cb : Can C b) (ka : Small C a) (kb : Small C b) :
    Can C (fun i => profileBound (a i) (b i)) := by
  simp only [profileBound,seeds,stampPool,card_product,card_powerset,card_range]
  generalize 4 = r, palette.card = z
  fpt

theorem Small.profileBoundCalc (ka : Small C a) (kb : Small C b) :
    Small C (fun i => profileBound (a i) (b i)) := by
  simp only [profileBound,seeds,stampPool,card_product,card_powerset,card_range]
  generalize 4 = r, palette.card = z
  fpt

end
end Lax715214Proofs
