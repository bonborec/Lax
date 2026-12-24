/-
Adapted from CliqueWidth/Basics2.lean in Stefan Szeider's clique-width lift formalization
(Proposition 4(a) of https://doi.org/10.5281/zenodo.25071327), MIT License,
Copyright (c) 2026 Stefan Szeider.
Changes: ported from Lean 4.37.0-rc2 to 4.33.0 (no module system), moved to the
local namespace, and reduced to the parts used for the simple lift.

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
import Lax334601Proofs.Lift.Basics
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Constructions for the upper direction of the lifting lemma

* `blocksG B m`: `m` disjoint copies of a graph `B` on `Fin m × W`; `LCWLe.blocks`.
* `pairG n G`: on `V × Fin n × Bool`, `n` clones of every vertex as cores (`true`) and one
  pendant guard (`false`) per core. Two cores are adjacent when their vertices are adjacent in
  `G` (any clones); each core is adjacent to its own guard.
* `LCWLe.pairG_of_CWLe`: from `CWLe d G` (and a vertex) the paired graph is realized with
  `d + 1` labels, cores on `0`, guards on `Fin.last d`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Lax334601Proofs.CliqueWidth

open SimpleGraph

variable {k : ℕ}

/-! ### Disjoint copies -/

/-- `m` disjoint copies of `B`, on `Fin m × W`. -/
def blocksG {W : Type*} (B : SimpleGraph W) (m : ℕ) : SimpleGraph (Fin m × W) where
  Adj p q := p.1 = q.1 ∧ B.Adj p.2 q.2
  symm := ⟨by
    rintro p q ⟨h1, h2⟩
    exact ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨by
    rintro p ⟨-, h⟩
    exact B.loopless.irrefl _ h⟩

theorem LCWLe.blocks_one {W : Type*} {B : SimpleGraph W} {lab : W → Fin k} (h : LCWLe k B lab) :
    LCWLe k (blocksG B 1) (fun p => lab p.2) := by
  refine h.of_iso' ⟨Equiv.uniqueProd W (Fin 1), ?_⟩ fun _ => rfl
  rintro ⟨a, x⟩ ⟨b, y⟩
  simp [blocksG, Subsingleton.elim a b]

/-- Disjoint copies of a realized labeled graph are realized, with the same labels. -/
theorem LCWLe.blocks {W : Type*} {B : SimpleGraph W} {lab : W → Fin k} (h : LCWLe k B lab)
    (n : ℕ) : LCWLe k (blocksG B (n + 1)) (fun p => lab p.2) := by
  induction n with
  | zero => exact h.blocks_one
  | succ n ih =>
    refine (ih.union h.blocks_one).of_iso
      ⟨(Equiv.sumProdDistrib _ _ _).symm.trans
        (Equiv.prodCongr finSumFinEquiv (Equiv.refl W)), ?_⟩ ?_
    · rintro (⟨a, x⟩ | ⟨a, x⟩) (⟨b, y⟩ | ⟨b, y⟩) <;>
        simp only [blocksG, Fin.ext_iff, Equiv.sumProdDistrib, Equiv.symm_mk, Equiv.trans_apply,
          Equiv.coe_fn_mk, Sum.elim_inl, Prod.map_apply, id_eq, Equiv.prodCongr_apply,
          Equiv.coe_refl, finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.val_eq_zero, true_and,
          sum_adj, Sum.elim_inr, finSumFinEquiv_apply_right, Fin.val_natAdd, add_zero, iff_false,
          not_and] <;> intro h <;> exfalso <;> omega
    · rintro (⟨a, x⟩ | ⟨a, x⟩) <;> rfl

/-! ### The paired graph -/

/-- The paired graph: `n` clones `(v, a, true)` of every vertex `v` (cores), and a guard
`(v, a, false)` for each core. -/
def pairG {V : Type*} (n : ℕ) (G : SimpleGraph V) : SimpleGraph (V × Fin n × Bool) where
  Adj p q := (p.2.2 = true ∧ q.2.2 = true ∧ G.Adj p.1 q.1) ∨
    (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2)
  symm := ⟨by
    rintro p q (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm, Ne.symm h3⟩⟩
  loopless := ⟨by
    rintro p (⟨-, -, h⟩ | ⟨-, -, h⟩)
    exacts [G.loopless.irrefl _ h, h rfl]⟩

/-- Labels of the paired graph: a core carries the old label (embedded by `castSucc`), a guard
the reserved label `Fin.last d`. -/
def plab {V : Type*} {n d : ℕ} (lab : V → Fin d) (p : V × Fin n × Bool) : Fin (d + 1) :=
  if p.2.2 then (lab p.1).castSucc else Fin.last d

/-- A graph isomorphism lifts to the paired graphs. -/
def pairIso {V W : Type*} (n : ℕ) {G : SimpleGraph V} {G' : SimpleGraph W} (φ : G ≃g G') :
    pairG n G ≃g pairG n G' where
  toEquiv := Equiv.prodCongr φ.toEquiv (Equiv.refl _)
  map_rel_iff' := by
    rintro ⟨v, a, r⟩ ⟨w, b, s⟩
    simp [pairG, φ.injective.eq_iff, φ.map_adj_iff]

/-- One edge between a core labeled `i` and a guard labeled `j`, on `Bool`. -/
theorem LCWLe.edge {i j : Fin k} (hij : i ≠ j) :
    LCWLe k (⊤ : SimpleGraph Bool) (fun r => if r then i else j) := by
  have h := ((LCWLe.vertex (⊥ : SimpleGraph Unit) fun _ => i).union
    (LCWLe.vertex (⊥ : SimpleGraph Unit) fun _ => j)).join i j hij
  refine h.of_iso' ⟨⟨fun r => if r then .inl () else .inr (), Sum.elim (fun _ => true)
    (fun _ => false), by rintro (_ | _) <;> rfl, by rintro (_ | _) <;> rfl⟩, ?_⟩ ?_
  · rintro (_ | _) (_ | _) <;> simp [hij, hij.symm]
  · rintro (_ | _) <;> rfl

/-- The paired graph of an expression is realized with one more label. -/
theorem Expr.pairG_LCWLe {d : ℕ} (n : ℕ) (e : Expr d) :
    LCWLe (d + 1) (pairG (n + 1) e.graph) (plab e.label) := by
  induction e with
  | vertex i =>
    have h := (LCWLe.edge (Fin.castSucc_ne_last i)).blocks n
    refine h.of_iso' ⟨Equiv.uniqueProd _ Unit, ?_⟩ ?_
    · rintro ⟨u, a, r⟩ ⟨w, b, s⟩
      simp [pairG, blocksG, Expr.graph]
    · rintro ⟨u, a, r⟩
      rfl
  | union e f ihe ihf =>
    refine (ihe.union ihf).of_iso' ⟨Equiv.sumProdDistrib _ _ _, ?_⟩ ?_
    · rintro ⟨u | u, a, r⟩ ⟨w | w, b, s⟩ <;> simp [pairG, Expr.graph, Equiv.sumProdDistrib]
    · rintro ⟨u | u, a, r⟩ <;> rfl
  | join i j hij e ih =>
    refine (ih.join i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective _ h))).of_eq
      ?_ fun _ => rfl
    ext ⟨u, a, r⟩ ⟨w, b, s⟩
    have hl : ∀ x : Fin d, Fin.last d ≠ x.castSucc := fun x h => Fin.castSucc_ne_last x h.symm
    cases r <;> cases s <;>
      simp only [pairG, ne_eq, plab, sup_adj, Bool.false_eq_true, Bool.true_eq_false, true_and,
        false_and, and_self, not_true_eq_false, not_false_eq_true, and_false, and_true, or_self,
        or_false, false_or, fromRel_adj, Prod.mk.injEq, not_and, ↓reduceIte, hl, Fin.castSucc_inj,
        Expr.graph]
    by_cases huw : u = w
    · subst huw
      have h1 : ¬ (e.label u = i ∧ e.label u = j) := fun ⟨h1, h2⟩ => hij (h1.symm.trans h2)
      simp only [h1, or_false, and_false, not_true_eq_false]
    · simp [huw]
  | relabel i j e ih =>
    refine (ih.relabel i.castSucc j.castSucc).of_eq rfl ?_
    rintro ⟨u, a, r⟩
    have hl : ∀ x : Fin d, Fin.last d ≠ x.castSucc := fun x h => Fin.castSucc_ne_last x h.symm
    cases r <;> simp only [plab, Bool.false_eq_true, ↓reduceIte, hl, Fin.castSucc_inj, Expr.label]
    split_ifs <;> rfl

/-- Labels after collapsing: cores on `0`, guards on `Fin.last d`. -/
def clab {V : Type*} {n d : ℕ} (p : V × Fin n × Bool) : Fin (d + 1) :=
  if p.2.2 then 0 else Fin.last d

/-- From `CWLe d G` and a vertex of `G`: the paired graph is realized with `d + 1` labels, cores
on `0`, guards on `Fin.last d`. -/
theorem LCWLe.pairG_of_CWLe {d : ℕ} (n : ℕ) {V : Type*} [Nonempty V] {G : SimpleGraph V}
    (h : CWLe d G) : LCWLe (d + 1) (pairG (n + 1) G) clab := by
  rcases h with h | ⟨e, ⟨φ⟩⟩
  · exact (not_isEmpty_of_nonempty V h).elim
  have h1 := ((e.pairG_LCWLe n).of_iso (pairIso (n + 1) φ) (lab' := plab (e.label ∘ φ.symm))
    (fun _ => by simp [plab, pairIso])).comp
    (fun x => if x = Fin.last d then Fin.last d else 0)
  refine h1.of_eq rfl ?_
  rintro ⟨u, a, r⟩
  cases r <;> simp [plab, clab, Fin.castSucc_ne_last]

end Lax334601Proofs.CliqueWidth
