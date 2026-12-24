/-
Adapted from CliqueWidth/Defs.lean in Stefan Szeider's clique-width lift formalization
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
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fintype.Sum

/-!
# Definitions: clique-width, gluing, finite index, the simple lift

The notions of the note, in the order in which the note introduces them.

Conventions (each one is used by the definitions below exactly as stated here):
* A graph is a Mathlib `SimpleGraph`: no loops, no multiple edges. "Finite" is a hypothesis
  where a statement needs it; an expression always yields a finite graph.
* `Fin k = {0, ..., k-1}` is the set of labels `[k]`.
* A `k`-expression uses four operations: a vertex with a label, disjoint union, join of two
  DISTINCT labels, relabeling of one label to another (relabeling `i` to `i` changes nothing).
* The empty graph (no vertices) is the value of no expression. By convention it has
  clique-width 0, so `CWLe k` holds for it for every `k`. For `k = 0` there is no expression
  (`Fin 0` is empty), so `CWLe 0 G` holds exactly for the empty graph. The theorems are stated
  for `k ≥ 1`.
* Clique-width is compared up to graph isomorphism.
* An `l`-labeled graph need not use every label; a context's sets `N i` are arbitrary.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Lax334601Proofs.CliqueWidth

/-- A `k`-expression: a term built from the four clique-width operations, labels in `Fin k`. -/
inductive Expr (k : ℕ) : Type
  /-- `vertex i`: a single vertex with label `i`. -/
  | vertex (i : Fin k)
  /-- `union e f`: the disjoint union of the graphs of `e` and `f`. -/
  | union (e f : Expr k)
  /-- `join i j hij e`: add an edge between every vertex with label `i` and every vertex with
  label `j`; the labels `i` and `j` must be distinct. -/
  | join (i j : Fin k) (hij : i ≠ j) (e : Expr k)
  /-- `relabel i j e`: every vertex with label `i` gets label `j`. -/
  | relabel (i j : Fin k) (e : Expr k)

namespace Expr

variable {k : ℕ}

/-- The vertex set of the graph of `e`: one vertex for each `vertex` leaf of `e`; a union takes
the disjoint union `e.V ⊕ f.V` of the two vertex sets. (Reducible, so that the vertex type of a
concrete expression unfolds to `Unit` and `⊕` in proofs.) -/
@[reducible] def V : Expr k → Type
  | vertex _ => Unit
  | union e f => e.V ⊕ f.V
  | join _ _ _ e => e.V
  | relabel _ _ e => e.V

/-- The vertex set of an expression is finite. -/
instance instFintypeV : (e : Expr k) → Fintype e.V
  | vertex _ => inferInstanceAs (Fintype Unit)
  | union e f =>
    letI := instFintypeV e
    letI := instFintypeV f
    inferInstanceAs (Fintype (e.V ⊕ f.V))
  | join _ _ _ e => instFintypeV e
  | relabel _ _ e => instFintypeV e

/-- The label of each vertex at the end of `e` (after all relabelings of `e`). -/
def label : (e : Expr k) → e.V → Fin k
  | vertex i => fun _ => i
  | union e f => Sum.elim e.label f.label
  | join _ _ _ e => e.label
  | relabel i j e => fun v => if e.label v = i then j else e.label v

/-- The graph of `e`. A vertex has no edges; a union is the disjoint sum `⊕g` (no edges between
the two parts); a join of `i, j` adds the edges `uv` with `u` labeled `i` and `v` labeled `j`;
a relabeling does not change the edges. -/
def graph : (e : Expr k) → SimpleGraph e.V
  | vertex _ => ⊥
  | union e f => e.graph ⊕g f.graph
  | join i j _ e => e.graph ⊔ SimpleGraph.fromRel (fun u v => e.label u = i ∧ e.label v = j)
  | relabel _ _ e => e.graph

end Expr

/-- `G` has clique-width at most `k`: `G` has no vertices, or some `k`-expression yields a graph
isomorphic to `G`. -/
def CWLe (k : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  IsEmpty V ∨ ∃ e : Expr k, Nonempty (e.graph ≃g G)

/-- Clique-width at most `k` is invariant under graph isomorphism. -/
theorem CWLe.of_iso {k : ℕ} {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (h : CWLe k G) (φ : G ≃g G') : CWLe k G' := by
  rcases h with h | ⟨e, ⟨ψ⟩⟩
  · exact Or.inl (φ.toEquiv.symm.isEmpty)
  · exact Or.inr ⟨e, ⟨ψ.trans φ⟩⟩

/-- The vertices of the simple lift `f(G)`: one apex, and for every copy `c ∈ {0, 1}` and every
vertex `v` of `G` a core `core c v` (the vertex `v` in copy `c`) and a guard `guard c v`. -/
inductive SimpleLiftVertex (V : Type*)
  /-- The apex. -/
  | apex
  /-- The core `core c v`: the vertex `v` in copy `c`. -/
  | core (c : Fin 2) (v : V)
  /-- The guard `guard c v` of the core `core c v`. -/
  | guard (c : Fin 2) (v : V)

/-- The simple lift `f(G)`: two disjoint copies of `G` with no edges between the copies, one
pendant vertex (guard) attached to every copy vertex (core), and one apex adjacent to exactly the
cores; no other edges. So two cores are adjacent when they lie in the same copy and their
vertices are adjacent in `G`; each core is adjacent to its own guard; the apex is adjacent to
every core. There are no edges between the two copies, between guards, or between the apex and a
guard. -/
def simpleLift {V : Type*} (G : SimpleGraph V) : SimpleGraph (SimpleLiftVertex V) where
  Adj x y := match x, y with
    | .core c v, .core d w => c = d ∧ G.Adj v w
    | .core c v, .guard d w => c = d ∧ v = w
    | .guard c v, .core d w => c = d ∧ v = w
    | .apex, .core _ _ => True
    | .core _ _, .apex => True
    | .apex, .apex => False
    | .apex, .guard _ _ => False
    | .guard _ _, .apex => False
    | .guard _ _, .guard _ _ => False
  symm := ⟨by
    rintro (_ | ⟨c, v⟩ | ⟨c, v⟩) (_ | ⟨d, w⟩ | ⟨d, w⟩) h <;> simp_all [G.adj_comm]⟩
  loopless := ⟨by
    rintro (_ | ⟨c, v⟩ | ⟨c, v⟩) h <;> simp_all⟩

end Lax334601Proofs.CliqueWidth
