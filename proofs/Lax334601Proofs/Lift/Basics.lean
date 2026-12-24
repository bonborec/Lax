/-
Adapted from CliqueWidth/Basics.lean in Stefan Szeider's clique-width lift formalization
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
import Lax334601Proofs.Lift.Defs

/-!
# Basic facts about `k`-expressions

* Labeled realization: `Realizes e G lab`, `LCWLe k G lab`, and `CWLe` through `LCWLe`.
* Restriction: an induced labeled subgraph of a realized labeled graph is realized;
  `CWLe k` passes to induced subgraphs.
* Closure: disjoint union, join of two distinct labels, relabeling by an arbitrary map
  `f : Fin k → Fin k`.
* `Expr.map` along an injective map of labels; monotonicity of `CWLe` in `k` through it.
* Vertex count and nonemptiness of `e.V`; a `1`-expression has no edges.
* Twins: two vertices with the same label at a node of an expression keep equal labels up to
  the root and have the same neighbors outside the node. A node is given by a one-hole context
  `ExprCtx` (a zipper).
-/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Lax334601Proofs.CliqueWidth

open SimpleGraph

variable {k : ℕ}

/-! ### Labeled realization -/

/-- `e` realizes the labeled graph `(G, lab)`: some isomorphism `e.graph ≃g G` carries the label
`e.label` to `lab`. -/
def Realizes (e : Expr k) {V : Type*} (G : SimpleGraph V) (lab : V → Fin k) : Prop :=
  ∃ φ : e.graph ≃g G, ∀ v, lab (φ v) = e.label v

/-- The labeled graph `(G, lab)` has labeled clique-width at most `k`: some `k`-expression
realizes it. (Only for graphs with at least one vertex; there is no empty expression.) -/
def LCWLe (k : ℕ) {V : Type*} (G : SimpleGraph V) (lab : V → Fin k) : Prop :=
  ∃ e : Expr k, Realizes e G lab

theorem Realizes.of_eq {e : Expr k} {V : Type*} {G G' : SimpleGraph V} {lab lab' : V → Fin k}
    (h : Realizes e G lab) (hG : G = G') (hl : ∀ v, lab v = lab' v) : Realizes e G' lab' := by
  subst hG
  obtain rfl : lab = lab' := funext hl
  exact h

/-- Realization is invariant under isomorphisms that respect the labels. -/
theorem Realizes.of_iso {e : Expr k} {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    {lab : V → Fin k} {lab' : W → Fin k} (h : Realizes e G lab) (ψ : G ≃g G')
    (hl : ∀ v, lab' (ψ v) = lab v) : Realizes e G' lab' := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.trans ψ, fun v => by simp [hl, hφ]⟩

theorem LCWLe.of_eq {V : Type*} {G G' : SimpleGraph V} {lab lab' : V → Fin k}
    (h : LCWLe k G lab) (hG : G = G') (hl : ∀ v, lab v = lab' v) : LCWLe k G' lab' :=
  let ⟨e, he⟩ := h; ⟨e, he.of_eq hG hl⟩

theorem LCWLe.of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    {lab : V → Fin k} {lab' : W → Fin k} (h : LCWLe k G lab) (ψ : G ≃g G')
    (hl : ∀ v, lab' (ψ v) = lab v) : LCWLe k G' lab' :=
  let ⟨e, he⟩ := h; ⟨e, he.of_iso ψ hl⟩

/-- Same as `LCWLe.of_iso`, with the isomorphism in the other direction. -/
theorem LCWLe.of_iso' {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    {lab : V → Fin k} {lab' : W → Fin k} (h : LCWLe k G lab) (ψ : G' ≃g G)
    (hl : ∀ w, lab' w = lab (ψ w)) : LCWLe k G' lab' :=
  h.of_iso ψ.symm fun v => by simp [hl]

/-- `CWLe` through labeled realizations: no vertices, or some labeling is realized. -/
theorem CWLe_iff_isEmpty_or_LCWLe {V : Type*} (G : SimpleGraph V) :
    CWLe k G ↔ IsEmpty V ∨ ∃ lab, LCWLe k G lab := by
  constructor
  · rintro (h | ⟨e, ⟨φ⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨fun v => e.label (φ.symm v), e, φ, fun v => by simp⟩
  · rintro (h | ⟨lab, e, φ, -⟩)
    exacts [Or.inl h, Or.inr ⟨e, ⟨φ⟩⟩]

/-- For a graph with a vertex, `CWLe k G` holds iff some labeling of `G` is realized. -/
theorem CWLe_iff_exists_LCWLe {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    CWLe k G ↔ ∃ lab, LCWLe k G lab := by
  rw [CWLe_iff_isEmpty_or_LCWLe]
  exact or_iff_right (not_isEmpty_of_nonempty V)

/-! ### Closure under the four operations -/

/-- A graph with exactly one vertex, labeled `i`, is realized by `vertex i`. -/
theorem Realizes.vertex {V : Type*} [Subsingleton V] [Nonempty V] (G : SimpleGraph V)
    {lab : V → Fin k} {i : Fin k} (hl : ∀ v, lab v = i) : Realizes (.vertex i) G lab := by
  let : Unique V := uniqueOfSubsingleton (Classical.arbitrary V)
  refine ⟨⟨Equiv.ofUnique Unit V, ?_⟩, fun _ => hl _⟩
  intro a b
  change G.Adj _ _ ↔ False
  rw [Subsingleton.elim (Equiv.ofUnique Unit V a) (Equiv.ofUnique Unit V b)]
  exact iff_false_intro (G.loopless.irrefl _)

theorem LCWLe.vertex {V : Type*} [Subsingleton V] [Nonempty V] (G : SimpleGraph V)
    (lab : V → Fin k) : LCWLe k G lab :=
  ⟨_, Realizes.vertex G (i := lab (Classical.arbitrary V)) fun v =>
    congrArg lab (Subsingleton.elim v _)⟩

/-- Disjoint union, labels kept. -/
theorem Realizes.union {e f : Expr k} {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {lab : V → Fin k} {lab' : W → Fin k} (he : Realizes e G lab) (hf : Realizes f H lab') :
    Realizes (.union e f) (G ⊕g H) (Sum.elim lab lab') := by
  obtain ⟨φ, hφ⟩ := he
  obtain ⟨ψ, hψ⟩ := hf
  refine ⟨⟨Equiv.sumCongr φ.toEquiv ψ.toEquiv, ?_⟩, ?_⟩
  · rintro (a | a) (b | b)
    exacts [φ.map_adj_iff, Iff.rfl, Iff.rfl, ψ.map_adj_iff]
  · rintro (v | v)
    exacts [hφ v, hψ v]

/-- Join of two distinct labels `i ≠ j`. -/
theorem Realizes.join {e : Expr k} {V : Type*} {G : SimpleGraph V} {lab : V → Fin k}
    (h : Realizes e G lab) (i j : Fin k) (hij : i ≠ j) :
    Realizes (.join i j hij e) (G ⊔ fromRel fun u v => lab u = i ∧ lab v = j) lab := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨⟨φ.toEquiv, ?_⟩, hφ⟩
  intro a b
  change (G ⊔ _).Adj (φ a) (φ b) ↔ (e.graph ⊔ _).Adj a b
  simp only [sup_adj, fromRel_adj, φ.map_adj_iff, hφ, φ.injective.ne_iff]

/-- Relabeling of one label `i` to `j`. -/
theorem Realizes.relabel {e : Expr k} {V : Type*} {G : SimpleGraph V} {lab : V → Fin k}
    (h : Realizes e G lab) (i j : Fin k) :
    Realizes (.relabel i j e) G fun v => if lab v = i then j else lab v := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ, fun v => ?_⟩
  change (if lab (φ v) = i then j else lab (φ v)) = (if e.label v = i then j else e.label v)
  rw [hφ v]

theorem LCWLe.union {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {lab : V → Fin k} {lab' : W → Fin k} (h : LCWLe k G lab) (h' : LCWLe k H lab') :
    LCWLe k (G ⊕g H) (Sum.elim lab lab') :=
  let ⟨_, he⟩ := h; let ⟨_, hf⟩ := h'; ⟨_, he.union hf⟩

theorem LCWLe.join {V : Type*} {G : SimpleGraph V} {lab : V → Fin k} (h : LCWLe k G lab)
    (i j : Fin k) (hij : i ≠ j) :
    LCWLe k (G ⊔ fromRel fun u v => lab u = i ∧ lab v = j) lab :=
  let ⟨_, he⟩ := h; ⟨_, he.join i j hij⟩

theorem LCWLe.relabel {V : Type*} {G : SimpleGraph V} {lab : V → Fin k} (h : LCWLe k G lab)
    (i j : Fin k) : LCWLe k G fun v => if lab v = i then j else lab v :=
  let ⟨_, he⟩ := h; ⟨_, he.relabel i j⟩

/-! ### Renaming labels along an injective map -/

/-- Rename every label of an expression along an injective map `f` (injectivity keeps the two
labels of a join distinct). -/
def Expr.map {k' : ℕ} (f : Fin k → Fin k') (hf : Function.Injective f) : Expr k → Expr k'
  | .vertex i => .vertex (f i)
  | .union e g => .union (e.map f hf) (g.map f hf)
  | .join i j hij e => .join (f i) (f j) (hf.ne hij) (e.map f hf)
  | .relabel i j e => .relabel (f i) (f j) (e.map f hf)

/-- `e.map f` builds the graph of `e`, with the labels of `e` mapped by `f`. -/
theorem Expr.realizes_map {k' : ℕ} (f : Fin k → Fin k') (hf : Function.Injective f)
    (e : Expr k) : Realizes (e.map f hf) e.graph (f ∘ e.label) := by
  induction e with
  | vertex i => exact Realizes.vertex _ fun _ => rfl
  | union e g ihe ihg =>
    exact (ihe.union ihg).of_eq rfl (by rintro (v | v) <;> rfl)
  | join i j hij e ih =>
    refine (ih.join (f i) (f j) (hf.ne hij)).of_eq ?_ fun _ => rfl
    simp only [Expr.graph, Function.comp_apply, hf.eq_iff]
  | relabel i j e ih =>
    refine (ih.relabel (f i) (f j)).of_eq rfl fun v => ?_
    simp only [Function.comp_apply, Expr.label, hf.eq_iff]
    split_ifs <;> rfl

theorem Realizes.map {k' : ℕ} {e : Expr k} {V : Type*} {G : SimpleGraph V} {lab : V → Fin k}
    (h : Realizes e G lab) (f : Fin k → Fin k') (hf : Function.Injective f) :
    Realizes (e.map f hf) G (f ∘ lab) := by
  obtain ⟨φ, hφ⟩ := h
  exact (e.realizes_map f hf).of_iso φ fun v => by simp [hφ]

theorem LCWLe.map {k' : ℕ} {V : Type*} {G : SimpleGraph V} {lab : V → Fin k}
    (h : LCWLe k G lab) (f : Fin k → Fin k') (hf : Function.Injective f) :
    LCWLe k' G (f ∘ lab) :=
  let ⟨_, he⟩ := h; ⟨_, he.map f hf⟩

/-! ### Closure, continued. Relabeling by an arbitrary map -/

/-- If `(G, lab)` is realized by a `k`-expression, then so is `(G, f ∘ lab)` for EVERY map
`f : Fin k → Fin k`. Proof: by induction on the number of labels used by `lab`. If `f` is
injective on the used labels, extend it to an injective map and rename (`LCWLe.map`); otherwise
merge two used labels with the same image by one relabeling. -/
theorem LCWLe.comp {V : Type*} {G : SimpleGraph V} {lab : V → Fin k} (h : LCWLe k G lab)
    (f : Fin k → Fin k) : LCWLe k G (f ∘ lab) := by
  classical
  induction hn : (Finset.univ.filter fun a => ∃ v, lab v = a).card using Nat.strong_induction_on
    generalizing lab with
  | _ n ih =>
  by_cases hinj : Set.InjOn f (Set.range lab)
  · obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (t := Finset.univ) (by simp)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
    exact (h.map _ (Subtype.val_injective.comp g.injective)).of_eq rfl fun v => hg _ ⟨v, rfl⟩
  · simp only [Set.InjOn, Set.mem_range, not_forall, exists_prop] at hinj
    obtain ⟨a, ⟨va, hva⟩, b, ⟨vb, hvb⟩, hab, hne⟩ := hinj
    have h' := h.relabel a b
    refine (ih _ ?_ h' rfl).of_eq rfl fun v => ?_
    · rw [← hn]
      refine Finset.card_lt_card ⟨?_, fun hsub => ?_⟩
      · intro x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨v, rfl⟩
        split_ifs
        exacts [⟨vb, hvb⟩, ⟨v, rfl⟩]
      · obtain ⟨v, hv⟩ := Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
          ⟨Finset.mem_univ a, va, hva⟩)) |>.2
        split_ifs at hv with h1
        exacts [hne hv.symm, h1 hv]
    · simp only [Function.comp_apply]
      split_ifs with h1
      · rw [h1, hab]
      · rfl

/-! ### Restriction -/

/-- The induced subgraph of a disjoint sum on `S` is the sum of the induced subgraphs on the two
parts of `S`. -/
def sumInduceIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    (G.induce (Sum.inl ⁻¹' S) ⊕g H.induce (Sum.inr ⁻¹' S)) ≃g (G ⊕g H).induce S where
  toEquiv := Equiv.subtypeSum.symm
  map_rel_iff' := by
    rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) <;> rfl

/-- The union case of restriction: a nonempty set `S` of vertices of `G ⊕g H` is realized if
its parts in `V` and in `W` are realized whenever they are nonempty. -/
theorem LCWLe.induce_sum {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {S : Set (V ⊕ W)} {lab : S → Fin k} (hS : S.Nonempty)
    (h1 : (Sum.inl ⁻¹' S).Nonempty →
      LCWLe k (G.induce (Sum.inl ⁻¹' S)) fun v => lab ⟨.inl v.val, v.property⟩)
    (h2 : (Sum.inr ⁻¹' S).Nonempty →
      LCWLe k (H.induce (Sum.inr ⁻¹' S)) fun v => lab ⟨.inr v.val, v.property⟩) :
    LCWLe k ((G ⊕g H).induce S) lab := by
  let lab' := Sum.elim (fun v : Sum.inl ⁻¹' S => lab ⟨.inl v.val, v.property⟩)
    fun v : Sum.inr ⁻¹' S => lab ⟨.inr v.val, v.property⟩
  by_cases n1 : (Sum.inl ⁻¹' S).Nonempty <;> by_cases n2 : (Sum.inr ⁻¹' S).Nonempty
  · exact ((h1 n1).union (h2 n2)).of_iso (sumInduceIso _ _ S)
      (by rintro (⟨a, ha⟩ | ⟨a, ha⟩) <;> rfl)
  · have : IsEmpty (Sum.inr ⁻¹' S) := ⟨fun ⟨x, hx⟩ => n2 ⟨x, hx⟩⟩
    refine ((h1 n1).of_iso (lab' := lab') (⟨(Equiv.sumEmpty _ _).symm, fun {a b} => Iff.rfl⟩ :
      _ ≃g (G.induce _ ⊕g H.induce (Sum.inr ⁻¹' S))) fun _ => rfl).of_iso
        (sumInduceIso _ _ S) ?_
    rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    exacts [rfl, (n2 ⟨a, ha⟩).elim]
  · have : IsEmpty (Sum.inl ⁻¹' S) := ⟨fun ⟨x, hx⟩ => n1 ⟨x, hx⟩⟩
    refine ((h2 n2).of_iso (lab' := lab') (⟨(Equiv.emptySum _ _).symm, fun {a b} => Iff.rfl⟩ :
      _ ≃g (G.induce (Sum.inl ⁻¹' S) ⊕g H.induce _)) fun _ => rfl).of_iso
        (sumInduceIso _ _ S) ?_
    rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    exacts [(n1 ⟨a, ha⟩).elim, rfl]
  · obtain ⟨x | x, hx⟩ := hS
    exacts [(n1 ⟨x, hx⟩).elim, (n2 ⟨x, hx⟩).elim]

/-- Restriction, for the graph of an expression: the restriction of `e` to a nonempty set `S`
of its vertices is realized by a `k`-expression, with the labels of `e`. -/
theorem Expr.restrict (e : Expr k) (S : Set e.V) (hS : S.Nonempty) :
    LCWLe k (e.graph.induce S) fun v => e.label v := by
  induction e with
  | vertex i =>
    have : Nonempty S := hS.to_subtype
    exact ⟨_, Realizes.vertex _ (i := i) fun _ => rfl⟩
  | union e f ihe ihf => exact LCWLe.induce_sum hS (ihe _) (ihf _)
  | join i j hij e ih =>
    refine ((ih S hS).join i j hij).of_eq ?_ fun _ => rfl
    ext u v
    simp [Expr.graph, Subtype.ext_iff]
  | relabel i j e ih => exact (ih S hS).relabel i j

/-- Restriction. If `(G, lab)` is realized by a `k`-expression and `ι` embeds a graph `G'`
with at least one vertex into `G` as an induced subgraph, then `(G', lab ∘ ι)` is realized by a
`k`-expression. -/
theorem Realizes.restrict {e : Expr k} {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    [Nonempty W] {lab : V → Fin k} (h : Realizes e G lab) (ι : G' ↪g G) :
    LCWLe k G' (lab ∘ ι) := by
  obtain ⟨φ, hφ⟩ := h
  let j : G' ↪g e.graph := ι.trans φ.symm.toEmbedding
  let ψ : G' ≃g e.graph.induce (Set.range j) :=
    ⟨Equiv.ofInjective j j.injective, fun {a b} => j.map_rel_iff⟩
  refine (e.restrict (Set.range j) (Set.range_nonempty j)).of_iso' ψ fun w => ?_
  change lab (ι w) = e.label (φ.symm (ι w))
  rw [← hφ, RelIso.apply_symm_apply]

theorem LCWLe.restrict {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} [Nonempty W]
    {lab : V → Fin k} (h : LCWLe k G lab) (ι : G' ↪g G) : LCWLe k G' (lab ∘ ι) :=
  let ⟨_, he⟩ := h; he.restrict ι

/-- Restriction, corollary. Clique-width at most `k` passes to induced subgraphs (the empty case
included). -/
theorem CWLe.of_embedding {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (h : CWLe k G) (ι : G' ↪g G) : CWLe k G' := by
  rcases isEmpty_or_nonempty W with hW | hW
  · exact Or.inl hW
  · rw [CWLe_iff_isEmpty_or_LCWLe] at h
    rcases h with hV | ⟨lab, hl⟩
    · exact (hV.false (ι (Classical.arbitrary W))).elim
    · exact (CWLe_iff_exists_LCWLe G').mpr ⟨_, hl.restrict ι⟩

end Lax334601Proofs.CliqueWidth
