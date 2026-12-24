import Lax334601.Recognition
import Lax334601Proofs.Ram.Graph
import Lax334601Proofs.Ram.Simulation
import Lax334601Proofs.Member.NP

/-! The encoding of the lifted graph, its correctness, and the composition of reductions. -/

namespace Lax334601Proofs

open Indexing Lax334601.Recognition Lax271696.GraphEncoding Lax271696.CliqueExpr
open Lax434930.PolynomialTime Lax117284.Problems Turing
open Lax334601Proofs.Transfer.Bits

/-- The registered encoding of the numbered `d`-fold lift of the ordinary graph. -/
noncomputable def result (d : ℕ) (A : Instance) : List ℕ :=
  CSR.encode (Connect.names A d) (Connect.rels d)

theorem encoded (d : ℕ) (A : Instance) :
    EncodesGraph (result d A) (Connect.names A d).length (Connect.graph A d) :=
  CSR.valid _ _ (Connect.rels_symm d) (Connect.rels_irrefl d) _ (fun _ _ => Iff.rfl)

theorem encoding_bits (y : List ℕ) :
    (y.flatMap Lax429075.Encoding.encodeNat).map Bool.toNat = Machine.encode y := by
  simp [Machine.encode, List.map_flatMap, Lax429075.Encoding.encodeNat]

/-- Every entry can be read back. The two headers fix the length, so
padding by zeros outside the list cannot introduce ambiguity. -/
theorem same_graph {x y : List ℕ} {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hx : EncodesGraph x n G) (hy : EncodesGraph y n H)
    (read : ∀ i, Machine.word x i = Machine.word y i) : G = H := by
  have eq : x = y := by
    have e : edgeCount x = edgeCount y := by
      simpa [edgeCount, List.getD, Machine.word] using read 1
    apply List.ext_getElem
    · rw [hx.length_eq, hy.length_eq, e]
    · intro i hi hj
      simpa [Machine.word, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using read i
  subst y
  ext i j
  rw [hx.adj_iff, hy.adj_iff]

noncomputable def answer (d : ℕ) (A : Instance) : Word := (result d A).flatMap Lax429075.Encoding.encodeNat

theorem correct (d : ℕ) (A : Instance) :
    answer d A ∈ CliqueWidthAtMost (7 + d) ↔ A.Positive := by
  have h := encoded d A
  constructor
  · rintro ⟨y, n, G, eq, hy, yes⟩
    have read (i : ℕ) : Machine.word (result d A) i = Machine.word y i := by
      rw [← Machine.decode_encode, ← Machine.decode_encode, ← encoding_bits, ← encoding_bits]
      unfold answer at eq
      rw [eq]
    have hn : (Connect.names A d).length = n := by
      rw [← h.vertexCount_eq, ← hy.vertexCount_eq]
      simpa [vertexCount, List.getD, Machine.word] using read 0
    subst n
    have same := same_graph h hy read
    subst G
    rcases yes with empty | e
    · have := Connect.names_pos A d
      omega
    · exact (Connect.lifted_iff A d).mp e
  · intro yes
    exact ⟨_, _, _, rfl, h, Or.inr ((Connect.lifted_iff A d).mpr yes)⟩

open Lax808846.Ram Lax808846.RamComputes in
theorem polynomial (d : ℕ) :
    ∃ (p : Program) (c e : ℕ), 0 < c ∧ ∀ A w, c * ((unary A).length + 1) ^ e ≤ 2 ^ w →
      ∃ t ≤ c * ((unary A).length + 1) ^ e,
        RunsTo w p ((unary A).length :: unary A) (Machine.encode (result d A)) t := by
  have ha : Machine.Input (Machine.Context.root unary Machine.input_bits) id := fun _ => rfl
  exact Machine.finish (ha.write d)

theorem natBits_eq (x : Word) : natBits x = x.map Bool.toNat := by
  unfold natBits
  apply List.map_congr_left
  intro b _
  cases b <;> rfl

/-- The RAM computes the binary encoding of the graph on every valid
unary input. Simulating it gives the second polynomial-time transducer. -/
theorem reduction (d : ℕ) :
    Nonempty (TM2ComputableInPolyTime Lax833301.ThreePartition.Instance.bits id (answer d)) := by
  obtain ⟨p, c, e, _, run⟩ := polynomial d
  apply Simulation.simulate _ _ p c e
  intro A w
  simp only [natBits_eq, bits, answer, encoding_bits]
  exact run A w

/-- Every language in NP reduces to clique-width at most `k` for `k ≥ 7`. -/
theorem hard (k : ℕ) (hk : 7 ≤ k) : NPHard (CliqueWidthAtMost k) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = 7 + d := ⟨k - 7, by omega⟩
  intro A hA
  obtain ⟨f, ⟨first⟩, hs⟩ := Lax833301.ThreePartition.hardness A hA
  choose I enc yes using hs
  let pre : TM2ComputableInPolyTime id Lax833301.ThreePartition.Instance.bits I :=
    { toTM2ComputableAux := first.toTM2ComputableAux
      time := first.time
      outputsFun := fun x => by
        rw [← enc x]
        exact first.outputsFun x }
  obtain ⟨second⟩ := reduction d
  exact ⟨answer d ∘ I, Lax334601Proofs.Transfer.TMCompose.comp pre second,
    fun x => (yes x).trans (correct d (I x)).symm⟩

/--
---
conclusion: Lax334601.Recognition.hardness
---
Membership: a certificate lists the nodes of a partition tree, fewer than twice as many as
vertices, each with a fork flag, two children, its vertex set and inner and outer labels.
Such trees are equivalent to `k`-expressions. A RAM decodes the instance and the certificate
from the pair, checks the registered graph encoding and every node condition with bounded
loops, and its simulation gives the polynomial-time verifier.

Hardness: fix `k ≥ 7` and write `k = 7 + d`. The unary 3-Partition hardness theorem
supplies a polynomial-time transducer whose output always encodes a valid
instance. From the instance the RAM builds the ordinary graph: 228 blocks,
each a copy of the partition tree of the eligible triples with its jobs, walls,
clocks and probes. A partition gives a valid seven-expression, and conversely
every seven-expression forces a block whose operand packs the items into the
triple trees, which yields a partition. The RAM then applies the simple lift `d`
times. Each lift adds an apex and two copies with a pendant vertex per vertex
and raises the clique-width by exactly one. The RAM writes the registered
encoding of the numbered graph, and its simulation gives the second transducer.
-/
theorem hardness (k : ℕ) (hk : 7 ≤ k) :
    Lax429075.Reductions.NPComplete (CliqueWidthAtMost k) :=
  ⟨Member.membership k, hard k hk⟩

end Lax334601Proofs
