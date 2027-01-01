import Lax715214Proofs.Cuts

/-! A support is stored by its saturation under equality of neighborhoods
on the other side. This lets us read rectangles in the original graph. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def hood (E : Edges) (Z : Vertices) (x : ℕ) := Z.filter (Adj E x)

def expand (E : Edges) (X Z : Vertices) (D : Family) :=
  X.filter fun x => hood E Z x ∈ D

def mask (E : Edges) (X Z T : Vertices) :=
  expand E X Z (T.image (hood E Z))

def masks (E : Edges) (X Z : Vertices) :=
  (X.image (hood E Z)).powerset.image (expand E X Z)

variable {E : Edges} {V X Y Z W T U A B : Vertices} {x y z : ℕ}

theorem hood_iff : hood E Z x = hood E Z y ↔ ∀ z ∈ Z, ink E x z = ink E y z := by
  constructor
  · intro h z hz
    have e : Adj E x z ↔ Adj E y z := by
      simpa [hood,hz] using (show z ∈ hood E Z x ↔ z ∈ hood E Z y by rw [h])
    simp [ink,e]
  · intro h
    ext z
    simp only [hood,mem_filter]
    exact and_congr_right fun hz => by rw [← ink_one,← ink_one,h z hz]

theorem hood_restrict (e : hood E Z x = hood E Z y) (le : W ⊆ Z) :
    hood E W x = hood E W y :=
  hood_iff.mpr fun _ h => hood_iff.mp e _ (le h)

theorem mem_mask : x ∈ mask E X Z T ↔ x ∈ X ∧ ∃ t ∈ T, hood E Z t = hood E Z x := by
  simp [mask,expand]

theorem mask_mem (E : Edges) (Z : Vertices) (tx : T ⊆ X) :
    mask E X Z T ∈ masks E X Z :=
  mem_image_of_mem _ (mem_powerset.mpr (image_mono _ tx))

theorem mask_sub (E : Edges) (Z : Vertices) (tx : T ⊆ X) : T ⊆ mask E X Z T :=
  fun x hx => mem_mask.mpr ⟨tx hx,x,hx,rfl⟩

theorem mask_side (E : Edges) (X Z T : Vertices) : mask E X Z T ⊆ X := filter_subset _ _

theorem mask_mono (E : Edges) (X Z : Vertices) (h : T ⊆ U) : mask E X Z T ⊆ mask E X Z U :=
  fun _ hx => by
    obtain ⟨a,t,k,e⟩ := mem_mask.mp hx
    exact mem_mask.mpr ⟨a,t,h k,e⟩

@[simp] theorem mask_empty (E : Edges) (X Z : Vertices) : mask E X Z ∅ = ∅ := by
  ext; simp [mem_mask]

theorem mask_union (E : Edges) (X Z T U : Vertices) :
    mask E X Z (T ∪ U) = mask E X Z T ∪ mask E X Z U := by
  ext; simp only [mask,expand,image_union,mem_filter,mem_union];tauto

theorem mask_biUnion {α : Type} (E : Edges) (X Z : Vertices) (F : Finset α)
    (f : α → Vertices) :
    mask E X Z (F.biUnion f) = F.biUnion (fun D => mask E X Z (f D)) := by
  ext x
  simp only [mem_mask,mem_biUnion]
  constructor
  · rintro ⟨a,t,⟨D,d,h⟩,e⟩; exact ⟨D,d,a,t,h,e⟩
  · rintro ⟨D,d,a,t,h,e⟩; exact ⟨a,t,⟨D,d,h⟩,e⟩

theorem mask_fold (E : Edges) (Y : Vertices) (tx : T ⊆ X) (wz : W ⊆ Z) :
    mask E Y W (mask E X Z T) = mask E Y W T := by
  refine Subset.antisymm ?_ (mask_mono _ _ _ (mask_sub _ _ tx))
  intro x hx
  obtain ⟨a,u,hu,e⟩ := mem_mask.mp hx
  obtain ⟨_,v,hv,d⟩ := mem_mask.mp hu
  exact mem_mask.mpr ⟨a,v,hv,(hood_restrict d wz).trans e⟩

theorem mask_fold_union (E : Edges) (Y : Vertices) (tx : T ⊆ X) (wz : W ⊆ Z)
    (ua : U ⊆ A) (wb : W ⊆ B) :
    mask E Y W (mask E X Z T ∪ mask E A B U) = mask E Y W (T ∪ U) := by
  rw [mask_union,mask_union E Y W T U,mask_fold E Y tx wz,mask_fold E Y ua wb]

theorem color_mask (E : Edges) (tx : T ⊆ X) (uz : U ⊆ Z) :
    color E (mask E X Z T) U = color E T U := by
  refine Subset.antisymm ?_ (color_mono E (mask_sub _ _ tx) Subset.rfl)
  intro k hk
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_color.mp hk
  obtain ⟨_,v,hv,e⟩ := mem_mask.mp hx
  exact mem_color.mpr ⟨_,hv,_,hy,hood_iff.mp e y (uz hy)⟩

theorem color_mask_right (E : Edges) (tx : T ⊆ X) (uz : U ⊆ Z) :
    color E T (mask E Z X U) = color E T U := by
  rw [color_comm,color_mask E uz tx,color_comm]

theorem color_masks (E : Edges) (tx : T ⊆ X) (uy : U ⊆ Y) (yz : Y ⊆ Z) (xw : X ⊆ W) :
    color E (mask E X Z T) (mask E Y W U) = color E T U := by
  rw [color_mask E tx ((mask_side _ _ _ _).trans yz),color_mask_right E (tx.trans xw) uy]

theorem red_mask_left (tx : T ⊆ X) (uz : U ⊆ Z) :
    Red E (mask E X Z T) U ↔ Red E T U := by unfold Red; rw [color_mask E tx uz]

theorem red_mask_right (tx : T ⊆ X) (uz : U ⊆ Z) :
    Red E T (mask E Z X U) ↔ Red E T U := by unfold Red; rw [color_mask_right E tx uz]

theorem small_hoods (xv : X ⊆ V) (sh : Shield E V X W) :
    (X.image (hood E (V \ X))).card ≤ W.card + 2^W.card := by
  let f := hood E (V \ X)
  have le : X.image f ⊆ W.image f ∪ W.powerset := by
    intro N hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    by_cases hw : x ∈ W
    · exact mem_union_left _ (mem_image_of_mem _ hw)
    apply mem_union_right
    apply mem_powerset.mpr
    intro y hy
    obtain ⟨h,e⟩ := mem_filter.mp hy
    obtain ⟨yv,yx⟩ := mem_sdiff.mp h
    exact (sh x (xv hx) hx y yv yx e).resolve_left hw
  exact (card_le_card le).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (card_powerset _).le))

theorem Covered.mask_card {b : ℕ} (h : Covered E V b X) :
    (masks E X (V \ X)).card ≤ 2^(b+2^b) := by
  obtain ⟨xv,W,c,sh⟩ := h
  apply card_image_le.trans
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by decide)
    ((small_hoods xv sh).trans (Nat.add_le_add c (Nat.pow_le_pow_right (by decide) c)))

theorem Covered.out {b : ℕ} (h : Covered E V b X) : Covered E V b (V \ X) := by
  obtain ⟨_,W,c,sh⟩ := h
  exact ⟨sdiff_subset,W,c,sh.out⟩

end
end Lax715214Proofs
