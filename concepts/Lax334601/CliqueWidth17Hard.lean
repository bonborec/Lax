import Lax334601.ThreePartition
import Lax271696.CliqueExpr
import Lax271696.GraphEncoding
import Lax808846.RamComputes

/-!
---
title: A polynomial-time reduction to clique-width at most seventeen
type: theorem
---
On a unary input, one word RAM program outputs a graph in polynomial time.
Its clique-width is at most 17 exactly when the instance has a solution.
The output is
independent of the word length once the polynomial bound fits in a word.
-/

namespace Lax334601.CliqueWidth17Hard
open ThreePartition Lax271696.CliqueExpr Lax271696.GraphEncoding
open Lax808846.Ram Lax808846.RamComputes

-- unary encodes a 3-Partition instance as a list of zeros and ones.
def unary (A : Instance) : List ℕ :=
  (A.m :: A.b :: (List.range (3*A.m)).map A.a).flatMap
    fun n => List.replicate n 1 ++ [0]

/-- Correct A y states that the output y is a correct result of the reduction applied to instance A. -/
def Correct (A : Instance) (y : List ℕ) : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    EncodesGraph y n G ∧
    -- A valid 17-expression for G exists if and only if (↔) A has a solution.
    ((∃ e : Expr n 17, ValidFor e G) ↔ Solves A)

/-- There exists a polynomial-time RAM program p that, given a unary 3-Partition instance, outputs a graph G, such that cw(G)≤17 if and only if the instance has a solution. -/
axiom reduction :
  ∃ (p : Program) (c d : ℕ) (out : Instance → List ℕ), 0 < c ∧
    ∀ A : Instance, Correct A (out A) ∧
      ∀ w : ℕ, c * ((unary A).length + 1)^d ≤ 2^w →
        -- Run p with w-bit words on the single input unary A. The underscore ignores the argument because the expected output is fixed as out A.
        ComputesInTime w p {unary A} (fun _ => out A)
          -- The running time
          (fun x => c * (x.length + 1)^d)

end Lax334601.CliqueWidth17Hard
