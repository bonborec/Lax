import Lax429075.Encoding
import Lax117284.Problems
import Lax271696.CliqueExpr
import Lax271696.GraphEncoding

/-!
---
title: NP-hardness of deciding clique-width at most 17
type: theorem
---
Recognizing graphs of clique-width at most 17 is NP-hard.
-/

namespace Lax334601.Hardness

open Lax434930.PolynomialTime Lax117284.Problems
open Lax271696.CliqueExpr Lax271696.GraphEncoding

/-- The language of graphs of clique-width at most 17. The empty graph
has clique-width zero. Words that fail to encode a graph are rejected. -/
def CliqueWidthAtMost17 : Language :=
  {x | ∃ (y : List ℕ) (n : ℕ) (G : SimpleGraph (Fin n)),
    x = y.flatMap Lax429075.Encoding.encodeNat ∧ EncodesGraph y n G ∧
      (n = 0 ∨ ∃ e : Expr n 17, ValidFor e G)}

/-- Recognition is NP-hard under polynomial-time many-one reductions. -/
axiom hardness : NPHard CliqueWidthAtMost17

end Lax334601.Hardness
