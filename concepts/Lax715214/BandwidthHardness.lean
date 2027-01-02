import Lax228581.TwinWidth
import Lax429075.Reductions
import Lax434930.NondeterministicPolynomialTime
import Lax528502.ColoringInstances
import Lax528502.ContractionInput
import Mathlib.Data.Nat.Dist

/-!
---
title: NP-hardness of computing twin-width at constant bandwidth
type: theorem
---
Given a graph of bandwidth at most $6 \cdot 10^8$, deciding
whether its twin-width is at most $16\,383$ is NP-complete.
-/

namespace Lax715214.BandwidthHardness

open Lax228581.TwinWidth Lax429075.Reductions
open Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime
open Lax528502.ContractionInput
open Lax528502.ColoringInstances (binary)

/-- The vertex numbering is the supplied layout. Each edge spans at most
`b` positions in this order. -/
def LayoutHasBandwidthAtMost {n : ℕ} (G : SimpleGraph (Fin n)) (b : ℕ) : Prop :=
  ∀ i j : Fin n, G.Adj i j → Nat.dist i.val j.val ≤ b

/-- The graph is encoded by its order and adjacency matrix in layout order.
Malformed encodings and layouts exceeding the bandwidth bound are rejected. -/
def recognition : Language :=
  {x | ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    x = binary (graph (Equiv.refl _) G) ∧
    LayoutHasBandwidthAtMost G (600_000_000) ∧ HasTwinWidthAtMost G 16_383}

axiom np_complete : NPComplete recognition

end Lax715214.BandwidthHardness
