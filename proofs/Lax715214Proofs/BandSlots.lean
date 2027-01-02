import Lax715214Proofs.BandPads

namespace Lax715214Proofs.Band

open Finset
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {o q : Owner N} {g h : Guard N}

theorem pad_slots (D : Spec N) (o : Owner N) :
    ((pad D o).image Prod.fst).card ≤ span o * 256 + bonus o := by
  rw [pad,image_union]
  apply (card_union_le ..).trans
  apply Nat.add_le_add _ (card_image_le.trans (extras_size o).le)
  let f (z : ℕ × ℕ) := (groupAt (home o) (start o + z.1),slotIndex (2*z.2))
  have small : (((range (span o)) ×ˢ range 256).image f).card ≤ span o * 256 :=
    card_image_le.trans (by rw [card_product,card_range,card_range])
  apply le_trans _ small
  apply card_le_card
  intro x hx
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hg
  refine mem_image.mpr ⟨(k/512,k/2%256),mem_product.mpr ⟨mem_range.mpr
    (alloc_bound (mem_range.mp hk)).1,mem_range.mpr (by omega)⟩,?_⟩
  simp only [f,allocate,slotIndex,Prod.mk.injEq,Equiv.apply_eq_iff_eq,
    Fin.mk.injEq,true_and]
  omega

theorem shared_whole {x : Slot N} {b : Bool} {p : Pos N} (h : (x,b) ∈ pad D (.shared p))
    (c : Bool) : (x,c) ∈ pad D (.shared p) := by
  simp [pad,extras] at h ⊢
  apply pool_mate h
  simp only [count,amount,bonus]
  split <;> decide

theorem choice_whole {x : Slot N} {b : Bool} {t : Triple N} (h : (x,b) ∈ pad D (.choice t))
    (c : Bool) : (x,c) ∈ pad D (.choice t) := by
  simp [pad,extras] at h ⊢
  apply pool_mate h
  simp only [count,amount,bonus]
  omega

theorem seed_group_pad (a : g ∈ pad D o) (hs : SeedGroup g.1.1) :
    Seed g.1 ∧ o = .single (terminal N,g.2) :=
  mem_extras.mp ((mem_union.mp a).resolve_left (fun k => (pool_home k).2 hs))

theorem pad_cell (a : g ∈ pad D o) : (groupRail g.1.1).1 = (home o).1 := by
  rcases mem_union.mp a with h|h
  · rw [(pool_home h).1]
  · have s := mem_extras.mp h
    rw [s.2]
    exact Fin.ext (Nat.add_right_cancel ((seed_last s.1.1).trans last_cell.symm))

theorem pad_place (a : g ∈ pad D o) : place D.cols (groupRail g.1.1) = place D.cols (home o) := by
  rcases mem_union.mp a with h|h
  · rw [(pool_home h).1]
  · have s := mem_extras.mp h
    rw [s.2]
    exact align_end D _ _ (seed_last s.1.1) last_cell

end Lax715214Proofs.Band
