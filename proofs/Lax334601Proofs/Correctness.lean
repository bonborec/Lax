import Lax334601.Hardness
import Lax334601Proofs.Upper
import Lax334601Proofs.Writer

namespace Lax334601Proofs

open Indexing Lax334601.Hardness Lax271696.GraphEncoding
open Lax429075.Encoding Lax434930.PolynomialTime

attribute [local irreducible] Reduction.output

theorem encoded (A : Instance) :
    EncodesGraph (Machine.result A) (Reduction.output A).length (Reduction.graph A) :=
  CSR.valid _ (Reduction.adjacent A) (Reduction.adjacent_symm A)
    (Upper.world A).irrefl (Reduction.graph A) (fun _ _ => Iff.rfl)

theorem encoding_bits (y : List ℕ) :
    (y.flatMap encodeNat).map Bool.toNat = Machine.encode y := by
  simp [Machine.encode,List.map_flatMap,encodeNat]

/-- Every entry can be read back. The two headers fix the length, so
padding by zeros outside the list cannot introduce ambiguity. -/
theorem same_graph {x y : List ℕ} {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hx : EncodesGraph x n G) (hy : EncodesGraph y n H)
    (read : ∀ i, Machine.word x i = Machine.word y i) : G = H := by
  have eq : x = y := by
    have e : edgeCount x = edgeCount y := by
      simpa [edgeCount,List.getD,Machine.word] using read 1
    apply List.ext_getElem
    · rw [hx.length_eq,hy.length_eq,e]
    · intro i hi hj
      simpa [Machine.word,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using read i
  subst y
  ext i j
  rw [hx.adj_iff,hy.adj_iff]

noncomputable def answer (A : Instance) : Word := (Machine.result A).flatMap encodeNat

/-- The vertex count is linear in the length of the unary input. -/
theorem correct_with_size (A : Instance) :
    (Reduction.output A).length ≤ 137 * (44 + 504*(unary A).length) ∧
    (answer A ∈ CliqueWidthAtMost17 ↔ A.Positive) := by
  refine ⟨Size.output_size A, ?_⟩
  have h := encoded A
  constructor
  · rintro ⟨y,n,G,eq,hy,yes⟩
    have read (i : ℕ) : Machine.word (Machine.result A) i = Machine.word y i := by
      rw [← Machine.decode_encode,← Machine.decode_encode,← encoding_bits,← encoding_bits]
      unfold answer at eq
      rw [eq]
    have hn : (Reduction.output A).length = n := by
      rw [← h.vertexCount_eq,← hy.vertexCount_eq]
      simpa [vertexCount,List.getD,Machine.word] using read 0
    subst n
    have same := same_graph h hy read
    subst G
    rcases yes with empty|e
    · have pos := (Chain.ix A 0 Reduction.Atom.universal).isLt
      unfold Chain.N at pos
      omega
    · exact (Upper.specification A).mp e
  · intro yes
    exact ⟨_,_,_,rfl,h,Or.inr ((Upper.specification A).mpr yes)⟩

end Lax334601Proofs
