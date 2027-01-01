import Lax715214Proofs.Sparse

/-! Bijections between finite sets of parts and their index sets. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {α β γ : Type} {s : Finset α} {t : Finset β} {u : Finset γ}
  {f : α → β} {g : β → γ} {x y : α}

structure Bij (s : Finset α) (t : Finset β) (f : α → β) : Prop where
  mem : ∀ ⦃x⦄, x ∈ s → f x ∈ t
  inj : ∀ ⦃x y⦄, x ∈ s → y ∈ s → f x = f y → x = y
  onto : ∀ ⦃y⦄, y ∈ t → ∃ x ∈ s, f x = y

namespace Bij

theorem id (s : Finset α) : Bij s s _root_.id :=
  ⟨fun _ h => h,fun _ _ _ _ e => e,fun _ h => ⟨_,h,rfl⟩⟩

theorem comp (b : Bij t u g) (a : Bij s t f) : Bij s u (g ∘ f) := by
  refine ⟨fun _ h => b.mem (a.mem h),fun _ _ h k e =>
    a.inj h k (b.inj (a.mem h) (a.mem k) e),?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := b.onto hz
  obtain ⟨x,hx,rfl⟩ := a.onto hy
  exact ⟨_,hx,rfl⟩

theorem image [DecidableEq β] (b : Bij s t f) : s.image f = t := by
  ext x
  exact mem_image.trans ⟨fun ⟨a,h,e⟩ => e ▸ b.mem h,fun h => b.onto h⟩

theorem of_inj [DecidableEq β] (f : α → β)
    (inj : ∀ ⦃x y⦄, x ∈ s → y ∈ s → f x = f y → x = y) : Bij s (s.image f) f :=
  ⟨fun _ h => mem_image_of_mem _ h,inj,fun _ h => mem_image.mp h⟩

theorem card (b : Bij s t f) : s.card = t.card :=
  card_bij (fun i _ => f i) (fun _ h => b.mem h)
    (fun _ h _ k => b.inj h k) (fun _ h => by obtain ⟨x,hx,e⟩ := b.onto h; exact ⟨_,hx,e⟩)

theorem inverse [Nonempty α] (b : Bij s t f) :
    ∃ r : β → α, Bij t s r ∧ (∀ x ∈ s, r (f x) = x) ∧ (∀ y ∈ t, f (r y) = y) := by
  let r := Function.invFunOn f (s : Set α)
  have a : Set.BijOn f (s : Set α) (t : Set β) :=
    ⟨fun _ h => b.mem h,fun _ h _ k => b.inj h k,fun _ h => b.onto h⟩
  have inv := a.invOn_invFunOn
  have v (x) (hx : x ∈ s) : r (f x) = x := inv.1 hx
  have w (y) (hy : y ∈ t) : f (r y) = y := inv.2 hy
  refine ⟨r,⟨?_,?_,?_⟩,v,w⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := b.onto hy
    rwa [v _ hx]
  · intro x y hx hy e
    exact (w _ hx).symm.trans ((congrArg f e).trans (w _ hy))
  exact fun _ hx => ⟨_,b.mem hx,v _ hx⟩

theorem of_card_le (s : Finset α) (t : Finset β) [Nonempty β] (le : s.card ≤ t.card) :
    ∃ f : α → β, Bij s (s.image f) f ∧ s.image f ⊆ t := by
  let a := Classical.arbitrary β
  let v : ↥s → ↥t := fun x => t.equivFin.symm (Fin.castLE le (s.equivFin x))
  let f (x : α) := if h : x ∈ s then (v ⟨x,h⟩).val else a
  have eq (x) (hx : x ∈ s) : f x = (v ⟨x,hx⟩).val := dif_pos hx
  refine ⟨f,of_inj _ ?_,image_subset_iff.mpr fun x hx => (eq _ hx).symm ▸ (v ⟨x,hx⟩).property⟩
  intro x y hx hy h
  rw [eq x hx,eq y hy] at h
  have e : v ⟨x,hx⟩ = v ⟨y,hy⟩ := Subtype.ext h
  have k : s.equivFin ⟨x,hx⟩ = s.equivFin ⟨y,hy⟩ :=
    Fin.ext (congrArg (fun w : Fin t.card => w.val) (t.equivFin.symm.injective e))
  exact congrArg Subtype.val (s.equivFin.injective k)

theorem index (s : Finset α) [Nonempty α] :
    ∃ f : ℕ → α, Bij (range s.card) s f := by
  obtain ⟨f,b,h⟩ := of_card_le s (range s.card) (card_range _).ge
  obtain ⟨r,i,_,_⟩ := b.inverse
  exact ⟨r,eq_of_subset_of_card_le h (by rw [card_range,b.card]) ▸ i⟩

end Bij
end
end Lax715214Proofs
