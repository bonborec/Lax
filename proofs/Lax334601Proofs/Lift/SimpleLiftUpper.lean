/-
Adapted from CliqueWidth/SimpleLiftUpper.lean in Stefan Szeider's clique-width lift formalization
(Proposition 4(a) of https://doi.org/10.5281/zenodo.25071327), MIT License,
Copyright (c) 2026 Stefan Szeider.
Changes: ported from Lean 4.37.0-rc2 to 4.33.0 (no module system), moved to the
local namespace, and given the three label lemmas of CliqueWidth/LiftUpper.lean.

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
import Lax334601Proofs.Lift.SimpleLiftDef

/-!
# The upper direction for the simple lift

`simpleLift_upper`: for `K ≥ 3`, `CWLe (K - 1) G → CWLe K (simpleLift G)`.
Construction: the paired graph with one clone `pairG 1 G`,
cores collapsed to `0`, guards on `Fin.last`; two disjoint copies (`LCWLe.blocks`); the apex on
`1`; join `1` to `0`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Lax334601Proofs.CliqueWidth

open SimpleGraph

namespace SimpleLiftUpper

variable {V : Type*}

theorem one_ne_last (e : ℕ) : (1 : Fin (e + 3)) ≠ Fin.last (e + 2) := by
  simp [Fin.ext_iff]

theorem one_ne_zero_lab (e : ℕ) : (1 : Fin (e + 3)) ≠ 0 := by
  simp

theorem zero_ne_last (e : ℕ) : (0 : Fin (e + 3)) ≠ Fin.last (e + 2) := by
  simp [Fin.ext_iff]

/-- Labels before the last join: the apex on `1`, cores on `0`, guards on `Fin.last`. -/
def sLab (e : ℕ) : Unit ⊕ (Fin 2 × (V × Fin 1 × Bool)) → Fin (e + 3) :=
  Sum.elim (fun _ => 1) fun p => clab p.2

/-- The simple lift as the apex plus two disjoint paired graphs, with the join of `1` to `0`. -/
def sIso (e : ℕ) (G : SimpleGraph V) :
    simpleLift G ≃g (((⊥ : SimpleGraph Unit) ⊕g blocksG (pairG 1 G) 2) ⊔
      fromRel fun u v => sLab e u = 1 ∧ sLab e v = 0) where
  toEquiv := simpleLiftVertexEquiv
  map_rel_iff' := by
    rintro (_ | ⟨c, v⟩ | ⟨c, v⟩) (_ | ⟨d, w⟩ | ⟨d, w⟩) <;>
      simp only [simpleLiftVertexEquiv, simpleLift, blocksG, pairG, sLab, clab, Equiv.coe_fn_mk,
        sup_adj, fromRel_adj, sum_adj, Sum.elim_inl, Sum.elim_inr] <;>
      simp [(one_ne_last e).symm, (one_ne_zero_lab e).symm, (zero_ne_last e).symm]

theorem simpleLift_upper' (e : ℕ) (G : SimpleGraph V) (h : CWLe (e + 2) G) :
    CWLe (e + 3) (simpleLift G) := by
  have : Nonempty (SimpleLiftVertex V) := ⟨.apex⟩
  refine (CWLe_iff_exists_LCWLe _).mpr ?_
  rcases isEmpty_or_nonempty V with hV | hV
  · have : Subsingleton (SimpleLiftVertex V) :=
      ⟨by rintro (_ | ⟨c, v⟩ | ⟨c, v⟩) (_ | ⟨d, w⟩ | ⟨d, w⟩) <;>
        first | rfl | exact (hV.false v).elim | exact (hV.false w).elim⟩
    exact ⟨fun _ => 0, LCWLe.vertex _ _⟩
  · have h1 := ((LCWLe.vertex (⊥ : SimpleGraph Unit) fun _ => (1 : Fin (e + 3))).union
      ((LCWLe.pairG_of_CWLe 0 h).blocks 1)).join 1 0 (one_ne_zero_lab e)
    exact ⟨_, h1.of_iso' (sIso e G) fun _ => rfl⟩

end SimpleLiftUpper

/-- Upper direction for the simple lift: for `K ≥ 3`, `CWLe (K - 1) G → CWLe K (simpleLift G)`
(the empty graph included). -/
theorem simpleLift_upper {K : ℕ} (hK : 3 ≤ K) {V : Type*} (G : SimpleGraph V)
    (h : CWLe (K - 1) G) : CWLe K (simpleLift G) := by
  obtain ⟨e, rfl⟩ : ∃ e, K = e + 3 := ⟨K - 3, by omega⟩
  exact SimpleLiftUpper.simpleLift_upper' e G (by simpa using h)

end Lax334601Proofs.CliqueWidth
