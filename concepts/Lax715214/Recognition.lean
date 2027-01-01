import Lax228581.Treewidth
import Lax528502.ContractionInput
import Lax808846.Ram
import Mathlib.Computability.Partrec

/-!
---
title: Recognizing twin-width at most 2 in FPT time parameterized by tree-width
type: theorem
---
Graphs of twin-width at most 2 can be recognized in FPT time,
parameterized by the width of a tree decomposition that is provided
alongside the graph.
-/

namespace Lax715214.Recognition

open Lax228581.Treewidth Lax228581.TwinWidth
open Lax528502.ContractionInput Lax808846.Ram

/-- Write the graph and the decomposition tree as their orders followed by
their adjacency matrices. Append the bag incidence matrix, one row per
tree node. All matrices are in row-major order. -/
noncomputable def input {n m : ℕ} (G : SimpleGraph (Fin n))
    (D : TreeDecomposition G) (order : Fin m ≃ D.Node) : List ℕ :=
  graph (Equiv.refl _) G ++ graph order D.tree ++
    matrix m n (fun i v => v ∈ D.bag (order i))

/-- One program works for every decomposition with at most
$n+1$ bags and every word length
large enough to address the time bound and store the input. It writes one
bit, accepting precisely the graphs of twin-width at most two. -/
axiom recognition_fpt :
    ∃ (p : Program) (f : ℕ → ℕ) (c : ℕ), Computable f ∧
      ∀ (n m k : ℕ) (G : SimpleGraph (Fin n)) (D : TreeDecomposition G)
        (order : Fin m ≃ D.Node),
        m ≤ n + 1 → (∀ i, (D.bag i).card ≤ k + 1) →
        let x := input G D order
        let bound := f k * (n + 1) ^ c
        ∀ W : ℕ, bound + x.length + 1 < 2 ^ W →
          ∃ (t b : ℕ), t ≤ bound ∧ RunsTo W p x [b] t ∧
            b ≤ 1 ∧ (b = 1 ↔ HasTwinWidthAtMost G 2)

end Lax715214.Recognition
