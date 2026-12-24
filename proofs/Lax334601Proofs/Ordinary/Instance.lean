import Lax334601Proofs.Ordinary.Lower
import Lax334601Proofs.CW7.Numbers

/-!
The ordinary graph of a unary 3-Partition instance: 228 blocks over the board of the
instance's tree and the items of its sizes. It has a seven-label partition tree exactly when
the instance is positive.
-/

namespace Lax334601Proofs.CW7.Ordinary

set_option autoImplicit false

open Lax833301.ThreePartition

variable (Q : Instance)

/-- The board of the instance. -/
abbrev qA : Board := (Numbers.tree Q).board

/-- The items of the instance. -/
abbrev qF : Tasks (Numbers.Item Q) := Item.tasks (Numbers.sizes Q) Numbers.sizes_pos

abbrev qJ : Jobs := (qF Q).J

theorem qA_symm : (qA Q).Symm := Shape.board_symm _
theorem qA_irrefl : (qA Q).Irrefl := Shape.board_irrefl _
theorem qJ_irrefl : (qJ Q).Irrefl := Item.tasks_irrefl _

theorem touch_symm : ∀ a b : Shade, a.touch b → b.touch a := by
  intro a b h; cases a <;> cases b <;> simp_all [Shade.touch]

theorem qJ_symm : (qJ Q).Symm := by
  rintro (⟨i, p, c⟩ | i) (⟨j, q, d⟩ | j) h
  · obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1.symm, h2.symm, touch_symm _ _ h3⟩
  · exact h
  · exact h
  · exact h

/-- The chosen red–blue edge of an item: in its first arm. -/
def qPair (a : Numbers.Item Q) : Pair (qJ Q) where
  r := .arm a ⟨0, Numbers.sizes_pos a⟩ .red
  b := .arm a ⟨0, Numbers.sizes_pos a⟩ .blue
  cr := rfl
  cb := rfl
  e := ⟨rfl, rfl, trivial⟩

theorem qCnbr : ∀ v, (qJ Q).col v = none → ∃ w, (qJ Q).edge v w ∧ (qJ Q).col w ≠ none := by
  rintro (⟨i, p, c⟩ | i) h
  · cases c with
    | red => cases h
    | blue => cases h
    | center => exact ⟨.arm i p .blue, ⟨rfl, rfl, trivial⟩, by simp [qJ, qF, Item.tasks, Item.col,
        Shade.col]⟩
  · cases h

instance : Nonempty (Numbers.Item Q) := ⟨.inl ⟨0, by have := Q.nonempty; omega⟩⟩

/-- The ordinary graph of the instance with 228 blocks. -/
abbrev qGraph : SimpleGraph (V 228 (qA Q) (qJ Q)) :=
  graph (qA_symm Q) (qJ_symm Q) (qA_irrefl Q) (qJ_irrefl Q)

theorem feasible_univ :
    Feasible (qA Q) (qJ Q) (fun _ => True) ↔ (qF Q).feasible (Numbers.tree Q) Finset.univ := by
  unfold Tasks.feasible Tasks.active
  simp only [Finset.mem_univ]

/-- **The ordinary step.** -/
theorem ordinary_iff :
    (∃ l : V 228 (qA Q) (qJ Q) → Label, Tree (qGraph Q).Adj (fun _ => True) l) ↔ Q.Positive := by
  rw [← Numbers.place_iff, ← Item.feasible_iff Numbers.sizes_pos, ← feasible_univ]
  constructor
  · rintro ⟨l, t⟩
    exact lower (qF Q) (qPair Q) (fun _ => rfl) (qA_symm Q) (qJ_symm Q) (qCnbr Q) le_rfl t
  · intro h
    exact upper (qA_symm Q) (qJ_symm Q) (qA_irrefl Q) (qJ_irrefl Q) h

end Lax334601Proofs.CW7.Ordinary
