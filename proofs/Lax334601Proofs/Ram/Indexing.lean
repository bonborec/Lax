import Lax833301.ThreePartition
import Mathlib.Data.List.FinRange

/-! Natural-number indices for the item paths and the RAM input. -/
namespace Lax334601Proofs.Indexing

abbrev Instance := Lax833301.ThreePartition.Instance
def Instance.a (A : Instance) (i : ℕ) :=
  if h : i < 3*A.m then A.size ⟨i,h⟩ else 0

theorem indices (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

theorem weights (A : Instance) :
    (List.range (3*A.m)).map A.a = (List.finRange (3*A.m)).map A.size := by
  rw [indices, List.map_map]
  simp [Function.comp_def, Instance.a]

def unary (A : Instance) : List ℕ :=
  (A.m :: A.b :: (List.range (3*A.m)).map A.a).flatMap
    fun n => List.replicate n 1 ++ [0]

theorem bits (A : Instance) : A.bits.map Bool.toNat = unary A := by
  unfold unary
  rw [weights]
  simp [Lax833301.ThreePartition.Instance.bits, Lax429075.Encoding.encodeNat,
    List.ofFn_eq_map, List.flatMap_def, Function.comp_def]

end Lax334601Proofs.Indexing
