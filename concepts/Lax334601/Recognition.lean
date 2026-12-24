import Lax429075.Encoding
import Lax117284.Problems
import Lax271696.CliqueExpr
import Lax271696.GraphEncoding

/-!
---
title: NP-completeness of clique-width recognition for every fixed bound of at least seven
type: theorem
---
For every fixed integer $k \ge 7$, deciding whether a finite simple graph
has clique-width at most $k$ is NP-complete.
-/

namespace Lax334601.Recognition

open Lax434930.PolynomialTime Lax117284.Problems
open Lax271696.CliqueExpr Lax271696.GraphEncoding

/-- The language of finite simple graphs of clique-width at most `k`.
The empty graph has width zero. Malformed encodings are rejected. -/
def CliqueWidthAtMost (k : ℕ) : Language :=
  {x | ∃ (y : List ℕ) (n : ℕ) (G : SimpleGraph (Fin n)),
    x = y.flatMap Lax429075.Encoding.encodeNat ∧ EncodesGraph y n G ∧
      (n = 0 ∨ ∃ e : Expr n k, ValidFor e G)}

/-- For each fixed bound of seven or more, recognition is NP-complete under
polynomial-time many-one reductions. -/
axiom hardness (k : ℕ) (hk : 7 ≤ k) : Lax429075.Reductions.NPComplete (CliqueWidthAtMost k)

end Lax334601.Recognition
