import Lax334601Proofs.Correctness
import Lax334601Proofs.Simulation

namespace Lax334601Proofs

open Indexing Lax334601.Hardness Lax117284.Problems
open Lax334601Proofs.Transfer.Bits
open Turing Lax434930.PolynomialTime

theorem natBits_eq (x : Word) : natBits x = x.map Bool.toNat := by
  unfold natBits
  apply List.map_congr_left
  intro b _
  cases b <;> rfl

/-- The RAM computes the binary encoding of the graph on every valid
unary input. Simulating it gives the second polynomial-time transducer. -/
theorem reduction :
    Nonempty (TM2ComputableInPolyTime Lax833301.ThreePartition.Instance.bits id answer) := by
  obtain ⟨p,c,d,_,run⟩ := Machine.polynomial
  apply Simulation.simulate _ _ p c d
  intro A w
  simp only [natBits_eq,bits,answer,encoding_bits]
  exact run A w

/--
---
conclusion: Lax334601.Hardness.hardness
---
The unary 3-Partition hardness theorem supplies a polynomial-time
transducer whose output always encodes a valid instance. Compose it with
the simulation of the graph construction. A partition yields an expression
using eleven base colors and six temporary colors. Conversely, counting
the occupied colors along a path in any such expression recovers a partition.
-/
theorem hardness : NPHard CliqueWidthAtMost17 := by
  intro A hA
  obtain ⟨f,⟨first⟩,hs⟩ := Lax833301.ThreePartition.hardness A hA
  choose I enc yes using hs
  let pre : TM2ComputableInPolyTime id Lax833301.ThreePartition.Instance.bits I :=
    { toTM2ComputableAux := first.toTM2ComputableAux
      time := first.time
      outputsFun := fun x => by
        rw [← enc x]
        exact first.outputsFun x }
  obtain ⟨second⟩ := reduction
  exact ⟨answer ∘ I, Lax334601Proofs.Transfer.TMCompose.comp pre second,
    fun x => (yes x).trans (correct_with_size (I x)).2.symm⟩

end Lax334601Proofs
