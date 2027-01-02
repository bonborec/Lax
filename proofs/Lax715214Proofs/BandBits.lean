import Lax715214Proofs.BandRails
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Lax715214Proofs.Band

open Finset
open scoped Classical

abbrev Bit := ZMod 2
abbrev Ix := Fin 12 → Bit

def digit (a : Bool) : Bit := if a then 1 else 0
theorem digit_inj : Function.Injective digit := by
  intro a b
  cases a <;> cases b <;> decide

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide
theorem digit_surj : Function.Surjective digit := by
  intro x
  rcases bit_cases x with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

theorem bit_self (x : Bit) : x+x = 0 := by revert x; decide
theorem bit_diff (x y b : Bit) (h : x ≠ y) : ¬(x = b ↔ y = b) := by
  revert x y b; decide
theorem bit_equ (x a b : Bit) : x+a = b ↔ x+b = a := by revert x a b; decide
theorem bit_change (x y a b : Bit) (h : a ≠ b) : x+a ≠ y+b ↔ ¬ x ≠ y := by
  revert x y a b; decide

@[simp] theorem indices : Fintype.card Ix = 4096 := by
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]; decide

def dot (x y : Ix) : Bit := ∑ i, x i * y i
def toggle (k : Fin 12) (x : Ix) : Ix := fun i => x i + if i = k then 1 else 0

@[simp] theorem toggle_toggle (k : Fin 12) (x : Ix) : toggle k (toggle k x) = x := by
  funext i
  simp only [toggle,add_assoc,bit_self,add_zero]

theorem dot_comm (x y : Ix) : dot x y = dot y x := by simp [dot,mul_comm]

@[simp] theorem dot_toggle_right (x y : Ix) (k : Fin 12) : dot x (toggle k y) = dot x y + x k := by
  simp [dot,toggle,mul_add,sum_add_distrib]

@[simp] theorem dot_toggle_left (x y : Ix) (k : Fin 12) : dot (toggle k x) y = dot x y + y k := by
  rw [dot_comm,dot_toggle_right,dot_comm]

@[simp] theorem zero_dot (x : Ix) : dot 0 x = 0 := by simp [dot]

theorem half (p : Ix → Prop) [DecidablePred p] (k : Fin 12)
    (h : ∀ x, p (toggle k x) ↔ ¬p x) :
    (univ.filter p).card = 2048 := by
  have eq : (univ.filter p).card = (univ.filter fun x => ¬p x).card := by
    apply card_bij (fun x _ => toggle k x)
    · intro x hx
      simp only [mem_filter,mem_univ,true_and,h,not_not] at hx ⊢
      exact hx
    · intro x _ y _ e
      simpa using congrArg (toggle k) e
    · intro y hy
      exact ⟨toggle k y,by simpa only [mem_filter,mem_univ,true_and,h] using hy,toggle_toggle ..⟩
  have hcard := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ,indices,← eq] at hcard
  omega

theorem dot_balance {x y : Ix} (ne : x ≠ y) (a b : Bit) :
    (univ.filter fun z => dot x z + a ≠ dot y z + b).card = 2048 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  apply half _ i
  intro z
  rw [dot_toggle_right,dot_toggle_right,add_right_comm _ _ a,add_right_comm _ _ b]
  exact bit_change _ _ _ _ hi

theorem dot_many (x : Ix) : 2048 ≤ (univ.filter fun z => dot x z = 0).card := by
  by_cases e : x = 0
  · simp [e]
  · have h := dot_balance e 0 1
    have same (z : Ix) : dot x z + 0 ≠ dot 0 z + 1 ↔ dot x z = 0 := by
      rcases bit_cases (dot x z) with he|he <;> simp [he]
    simp only [same] at h
    exact h.ge

/-- The orbits of the first-coordinate flip each have a unique
member whose first coordinate is zero. -/
def base (x : Ix) : Ix := if x 0 = 0 then x else toggle 0 x

@[simp] theorem base_zero (x : Ix) : base x 0 = 0 := by
  rcases bit_cases (x 0) with h|h
  · simp [base,h]
  · simp only [base,h,one_ne_zero,if_false,toggle,if_true,bit_self]

theorem base_eq {x y : Ix} (h : base x = base y) : x = y ∨ x = toggle 0 y := by
  unfold base at h
  split at h <;> split at h
  · exact .inl h
  · exact .inr h
  · exact .inr (by simpa using congrArg (toggle 0) h)
  · exact .inl (by simpa using congrArg (toggle 0) h)

theorem base_size : (univ.filter fun x : Ix => x 0 = 0).card = 2048 := by
  apply half _ 0
  intro x
  simp only [toggle,if_true]
  rcases bit_cases (x 0) with h|h <;> simp [h,bit_self]

end Lax715214Proofs.Band
