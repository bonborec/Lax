/-
Adapted from CliqueWidth/SimpleLiftDef.lean in Stefan Szeider's clique-width lift formalization
(Proposition 4(a) of https://doi.org/10.5281/zenodo.25071327), MIT License,
Copyright (c) 2026 Stefan Szeider.
Changes: ported from Lean 4.37.0-rc2 to 4.33.0 (no module system), moved to the
local namespace, and without the unused `Fintype` instance.

MIT License

Copyright (c) 2026 Stefan Szeider

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Lax334601Proofs.Lift.Defs

/-!
# The simple lift: vertex equivalence

The simple lift `simpleLift` is defined in `Defs.lean`. This file gives its vertices as the apex
or (copy, vertex of the paired graph). The simple lift is used for
the lower direction (`simpleLift_lower`, `LiftLower.lean`) and the upper direction
(`simpleLift_upper`, `SimpleLiftUpper.lean`) of the lifting lemma, `simpleLift_iff` in `T2.lean`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Lax334601Proofs.CliqueWidth

/-- The vertices of the simple lift as the apex or (clone, vertex of the paired graph). -/
def simpleLiftVertexEquiv {V : Type*} :
    SimpleLiftVertex V ≃ Unit ⊕ (Fin 2 × (V × Fin 1 × Bool)) where
  toFun
    | .apex => .inl ()
    | .core c v => .inr (c, v, 0, true)
    | .guard c v => .inr (c, v, 0, false)
  invFun
    | .inl _ => .apex
    | .inr (c, v, _, true) => .core c v
    | .inr (c, v, _, false) => .guard c v
  left_inv := by rintro (_ | ⟨c, v⟩ | ⟨c, v⟩) <;> rfl
  right_inv := by
    rintro (⟨⟩ | ⟨c, v, x, _ | _⟩)
    · rfl
    all_goals (obtain rfl : x = 0 := Subsingleton.elim _ _; rfl)

end Lax334601Proofs.CliqueWidth
