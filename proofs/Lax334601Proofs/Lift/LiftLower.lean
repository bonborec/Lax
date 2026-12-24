/-
Adapted from CliqueWidth/LiftLower.lean in Stefan Szeider's clique-width lift formalization
(Proposition 4(a) of https://doi.org/10.5281/zenodo.25071327), MIT License,
Copyright (c) 2026 Stefan Szeider.
Changes: ported from Lean 4.37.0-rc2 to 4.33.0 (no module system), moved to the
local namespace, and reduced to the simple lift.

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
import Lax334601Proofs.Lift.Basics2
import Lax334601Proofs.Lift.Spine
import Lax334601Proofs.Lift.SimpleLiftDef

/-!
# Lower direction of the lifting lemma

* `simpleLift_lower`: `CWLe k (simpleLift G) → CWLe (k - 1) G` for the simple lift (one apex,
two anticomplete copies of `G`, a pendant guard at every copy vertex, the apex adjacent to all
copy vertices). It is an application of the spine theorem `spine_theorem`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Lax334601Proofs.CliqueWidth

open SimpleGraph Set

/-- The cores of one copy induce a copy of `G`. -/
def simpleCoreEmbedding {V : Type*} (G : SimpleGraph V) (c : Fin 2) :
    G ↪g (simpleLift G).induce (range (SimpleLiftVertex.core c)) where
  toFun v := ⟨.core c v, v, rfl⟩
  inj' v w h := by
    have h' : SimpleLiftVertex.core c v = .core c w := congrArg Subtype.val h
    cases h'
    rfl
  map_rel_iff' {v w} := by
    change (c = c ∧ G.Adj v w) ↔ G.Adj v w
    exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

/-- The guard of a core (any value on the apex and on guards). -/
def simpleGuardOf {V : Type*} : SimpleLiftVertex V → SimpleLiftVertex V
  | .core c v => .guard c v
  | x => x

/-- Lower direction for the simple lift. -/
theorem simpleLift_lower {k : ℕ} {V : Type*} (G : SimpleGraph V)
    (h : CWLe k (simpleLift G)) : CWLe (k - 1) G := by
  have hg : ∀ c, ∀ x ∈ range (SimpleLiftVertex.core (V := V) c),
      ¬ (simpleLift G).Adj .apex (simpleGuardOf x) ∧
      ∀ y ∈ range (SimpleLiftVertex.core (V := V) c),
        ((simpleLift G).Adj (simpleGuardOf x) y ↔ y = x) := by
    rintro c _ ⟨v, rfl⟩
    refine ⟨fun h' => h', ?_⟩
    rintro _ ⟨w, rfl⟩
    change (c = c ∧ v = w) ↔ _
    simp [eq_comm]
  rcases spine_theorem h .apex (range (SimpleLiftVertex.core 0))
      (range (SimpleLiftVertex.core 1))
      (by rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ h'; exact absurd h'.1 (by decide))
      (by rintro _ ⟨v, rfl⟩; trivial) (by rintro _ ⟨v, rfl⟩; trivial) simpleGuardOf
      (hg 0) (hg 1) with h' | h'
  · exact h'.of_embedding (simpleCoreEmbedding G 0)
  · exact h'.of_embedding (simpleCoreEmbedding G 1)

end Lax334601Proofs.CliqueWidth
