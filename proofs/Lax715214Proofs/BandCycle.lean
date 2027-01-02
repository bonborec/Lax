import Lax715214Proofs.BandSpec
import Mathlib.Tactic.IntervalCases

namespace Lax715214Proofs.Band

open Finset
open scoped Classical

abbrev Group (N : ℕ) := ZMod (24000*N)

variable {N : ℕ}

def successive (g h : Group N) := g+1 = h ∨ h+1 = g
def solid (g h : Group N) := g = h ∨ g+4 = h ∨ h+4 = g

theorem successive_symm {g h : Group N} (s : successive g h) : successive h g := Or.symm s
theorem solid_symm {g h : Group N} (s : solid g h) : solid h g := s.imp Eq.symm Or.symm

def bandOffsets : Finset ℤ := {-4,-1,0,1,4}

def fast (g : Group N) : Finset (Group N) := {g+1,g-1}
def slow (g : Group N) : Finset (Group N) := {g,g+4,g-4}
def five (g : Group N) := fast g ∪ slow g

@[simp] theorem mem_fast {g h : Group N} : h ∈ fast g ↔ successive g h := by
  simp [fast,successive,eq_sub_iff_add_eq,eq_comm (a := h) (b := g+1)]

@[simp] theorem mem_slow {g h : Group N} : h ∈ slow g ↔ solid g h := by
  simp [slow,solid,eq_sub_iff_add_eq,eq_comm (a := h) (b := g),eq_comm (a := h) (b := g+4)]

@[simp] theorem mem_five {g h : Group N} : h ∈ five g ↔ successive g h ∨ solid g h :=
  by simp [five]

theorem five_image (g : Group N) : five g = bandOffsets.image (fun i : ℤ => g+i) := by
  ext h
  simp [bandOffsets,fast,slow,five,sub_eq_add_neg]
  tauto

variable [NeZero N]
theorem wide : 24000 ≤ 24000*N := by have := NeZero.ne N; omega

theorem group_cast {a b : ℤ} (h : (a : Group N) = b)
    (lo : -100 ≤ b-a) (hi : b-a ≤ 100) : a = b := by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have w := wide (N := N)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega)
  omega

theorem mem_offset {i : ℤ} (h : i ∈ bandOffsets) : -4 ≤ i ∧ i ≤ 4 := by
  simp [bandOffsets] at h
  omega

theorem five_size (g : Group N) : (five g).card = 5 := by
  rw [five_image,card_image_of_injOn]
  · decide
  intro i hi j hj e
  have := mem_offset hi
  have := mem_offset hj
  exact group_cast (add_left_cancel e) (by omega) (by omega)

theorem fast_size (g : Group N) : (fast g).card = 2 := by
  have w := five_size g
  have le : (slow g).card ≤ 3 := (card_insert_le ..).trans (Nat.succ_le_succ card_le_two)
  have := card_union_le (fast g) (slow g)
  have h : (fast g).card ≤ 2 := card_le_two
  unfold five at w
  omega

theorem slow_size (g : Group N) : (slow g).card = 3 := by
  have w := five_size g
  have le : (slow g).card ≤ 3 := (card_insert_le ..).trans (Nat.succ_le_succ card_le_two)
  have := card_union_le (fast g) (slow g)
  have h := fast_size g
  unfold five at w
  omega

theorem fast_not_slow {g h : Group N} (a : successive g h) : ¬solid g h := by
  have dis : Disjoint (fast g) (slow g) := by
    apply card_union_eq_card_add_card.mp
    change (five g).card = _
    rw [five_size,fast_size,slow_size]
  exact fun b => disjoint_left.mp dis (mem_fast.mpr a) (mem_slow.mpr b)

theorem successive_ne {g h : Group N} (a : successive g h) : g ≠ h :=
  fun e => fast_not_slow a (.inl e)

theorem offset_overlap (d : ℤ) (lo : -8 ≤ d) (hi : d ≤ 8) (ne : d ≠ 0) :
    (bandOffsets.filter fun i => i + d ∈ bandOffsets).card ≤ 2 := by
  interval_cases d <;> first | contradiction | decide

theorem five_overlap {g h : Group N} (ne : g ≠ h) : (five g ∩ five h).card ≤ 2 := by
  rw [five_image,five_image]
  rcases (bandOffsets.image (fun i : ℤ => g+i) ∩ bandOffsets.image (fun j : ℤ => h+j)).eq_empty_or_nonempty
    with e|⟨k,hk⟩
  · simp [e]
  obtain ⟨a,ha,ak⟩ := mem_image.mp (mem_inter.mp hk).1
  obtain ⟨b,hb,bk⟩ := mem_image.mp (mem_inter.mp hk).2
  have := mem_offset ha
  have := mem_offset hb
  have neq : b-a ≠ 0 := by
    intro z
    have := sub_eq_zero.mp z
    subst b
    exact ne (add_right_cancel (ak.trans bk.symm))
  apply le_trans _ (offset_overlap (b-a) (by omega) (by omega) neq)
  apply le_trans _ (card_image_le (f := fun i : ℤ => g+i))
  apply card_le_card
  intro l hl
  obtain ⟨i,hi,il⟩ := mem_image.mp (mem_inter.mp hl).1
  obtain ⟨j,hj,jl⟩ := mem_image.mp (mem_inter.mp hl).2
  refine mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,?_⟩,il⟩
  have e : (↑(i+(b-a)) : Group N) = j := by
    have eq1 : g + ↑a = h + ↑b := ak.trans bk.symm
    have eq2 : g + ↑i = h + ↑j := il.trans jl.symm
    push_cast
    linear_combination eq2 - eq1
  have := mem_offset hi
  have := mem_offset hj
  rwa [group_cast e (by omega) (by omega)]

theorem val_add_small (g : Group N) (k : ℕ) (hk : k ≤ 4) :
    (g + (k : Group N)).val = g.val + k ∨
      (g + (k : Group N)).val + 24000*N = g.val + k := by
  have w := wide (N := N)
  have e := ZMod.val_natCast_of_lt (by omega : k < 24000*N)
  by_cases h : g.val + (k : Group N).val < 24000*N
  · exact .inl (by rw [ZMod.val_add_of_lt h,e])
  · exact .inr (by rw [ZMod.val_add_of_le (le_of_not_gt h)]; omega)

theorem close_val {g h : Group N} (e : h ∈ five g) :
    Nat.dist g.val h.val ≤ 4 ∨ 24000*N ≤ Nat.dist g.val h.val + 4 := by
  have one (a : Group N) := val_add_small a 1 (by decide)
  have four (a : Group N) := val_add_small a 4 (by decide)
  have og := one g
  have oh := one h
  have fg := four g
  have fh := four h
  simp only [Nat.cast_one,Nat.cast_ofNat] at og oh fg fh
  simp only [mem_five,successive,solid] at e
  simp only [Nat.dist]
  rcases e with (e|e)|e|e|e <;> have ev := congrArg ZMod.val e <;> omega

end Lax715214Proofs.Band
