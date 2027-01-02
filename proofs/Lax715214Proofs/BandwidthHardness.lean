import Lax715214Proofs.BandMatrix
import Lax429075.SATHard

namespace Lax715214Proofs

open Lax715214.BandwidthHardness Lax429075.Reductions Lax429075.Satisfiability
open Lax528502Proofs Lax434930.PolynomialTime Lax528502.ColoringInstances
open Lax434930.NondeterministicPolynomialTime Lax228581.TwinWidth

namespace Band

theorem reduction_poly : Nonempty (Turing.TM2ComputableInPolyTime id id reduction) := by
  obtain ⟨f,poly,eq⟩ := Poly.output_poly (ts := id) (WordPrograms.identity SatMarks.native)
  obtain ⟨a⟩ := SatMarks.polynomial
  obtain ⟨b⟩ := (Lax759944.TuringRamPolytimeEquivalence.ramPolytime_iff_turingPolytime _).mp poly
  obtain ⟨c⟩ := BinaryBridge.output_poly
  obtain ⟨ab⟩ := SymbolComposition.comp a b
  apply BinaryBridge.changeIO (SymbolComposition.comp ab c) id (fun _ => rfl)
  intro w
  exact congrArg binary (eq (SatMarks.parse w))

/-- On every input, including a no-instance, the reduction produces a
graph with a valid layout. Only the twin-width test depends on membership
in the source language. -/
theorem bounded_hardness (A : Language) (h : A ∈ NP) :
    ∃ f : Word → Word, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      ∀ x, ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
        f x = binary (Lax528502.ContractionInput.graph (Equiv.refl _) G) ∧
        LayoutHasBandwidthAtMost G 600_000_000 ∧
        (x ∈ A ↔ HasTwinWidthAtMost G 16_383) := by
  obtain ⟨f,⟨a⟩,e⟩ := Lax429075.SATHard.hardness A h
  obtain ⟨b⟩ := reduction_poly
  refine ⟨reduction ∘ f,Lax434930Proofs.PolynomialComposition.comp a b,fun x => ?_⟩
  exact ⟨_,instanceGraph (SatMarks.parse (f x)),rfl,bandwidth _,
    (e x).trans (reduction_correct (f x))⟩

end Band

/--
---
conclusion: Lax715214.BandwidthHardness.np_complete
---
The certificate records a sequence of partitions. For each part at each
stage it assigns distinct labels below $16\,383$ to its red neighbors.
The verifier also checks the encoding and the span of every edge.

For hardness, expand a CNF formula into a grid. Adjacent copies of a
variable must agree, and a chain of implications in each row requires
a true literal in that row. Each resulting clause uses at most three
variables. Two tracks place the signals for a clause near the variables
they test, even when the signals themselves are far apart.

Consider the last partition before a guard first merges. The terminal
signal pair must already have merged. For each nonempty clause, consider
the first signal pairing in the suffix beginning at its layer. The red
degree bound forces this pairing to occur in that layer and to witness
a true literal. Conversely, a satisfying assignment allows the signal
pairs to merge in layer order, after which the guards and the remaining
parts can be contracted within the same bound.

Sorting the tracks by physical position gives the supplied layout.
The reduction computes ranks by counting earlier positions and writes
the adjacency matrix in this order in polynomial time. Both positive
and negative instances have bandwidth at most $6\cdot 10^8$ in the
displayed order, hence also in an optimal order.
-/
theorem bandwidth_np_complete : NPComplete recognition := by
  refine ⟨Band.Check.membership,fun A h => ?_⟩
  obtain ⟨f,poly,valid⟩ := Band.bounded_hardness A h
  refine ⟨f,poly,fun x => ?_⟩
  obtain ⟨n,G,eq,layout,answer⟩ := valid x
  rw [eq,Band.encoded_iff G layout]
  exact answer

end Lax715214Proofs
