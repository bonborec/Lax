import Lax334601Proofs.Expression
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

namespace Lax334601Proofs.Copies
open Lax271696.CliqueExpr Expression

variable {n k m : ℕ} {G : SimpleGraph (Fin n)} {e : Expr n k}

/-- Each split copy supplies its universal probe and a vertex on the other side. -/
theorem split_bound (h : Context G e) (p x : Fin m → Fin n)
    (cut : ∀ i, p i ∈ verts e ↔ x i ∉ verts e)
    (pivot : ∀ i j, G.Adj (p i) (x j) ↔ j ≤ i) : m ≤ 2*k := by
  classical
  let v := fun i => if p i ∈ verts e then p i else x i
  have inside (i) : v i ∈ verts e := by
    unfold v
    split <;> grind
  choose f hf using fun i => has_color e (inside i)
  let tag := fun i => (decide (p i ∈ verts e), f i)
  have strict (i j) (lt : i < j) : tag i ≠ tag j := by
    intro eq
    have same : p i ∈ verts e ↔ p j ∈ verts e := by simpa [tag] using congrArg Prod.fst eq
    have col : f i = f j := congrArg Prod.snd eq
    have hi := hf i
    rw [col] at hi
    have hj := hf j
    by_cases pi : p i ∈ verts e
    · simp only [v, if_pos pi, if_pos (same.mp pi)] at hi hj
      exact (Nat.not_le.mpr lt) ((pivot i j).mp
        (h.persist hj hi ((cut j).mp (same.mp pi)) ((pivot j j).mpr le_rfl)))
    · have pj := mt same.mpr pi
      simp only [v, if_neg pi, if_neg pj] at hi hj
      exact (Nat.not_le.mpr lt) ((pivot i j).mp
        (h.persist hi hj pi ((pivot i i).mpr le_rfl).symm).symm)
  have inj : Function.Injective tag := by
    intro i j eq
    exact le_antisymm (le_of_not_gt fun lt => strict j i lt eq.symm)
      (le_of_not_gt fun lt => strict i j lt eq)
  simpa using Fintype.card_le_of_injective tag inj
end Lax334601Proofs.Copies
