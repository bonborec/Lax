/-
Adapted from CliqueWidth/Spine.lean in Stefan Szeider's clique-width lift formalization
(Proposition 4(a) of https://doi.org/10.5281/zenodo.25071327), MIT License,
Copyright (c) 2026 Stefan Szeider.
Changes: ported from Lean 4.37.0-rc2 to 4.33.0 (no module system) and moved to the
local namespace.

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
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Push

/-!
# The spine theorem (general part of the lower direction of the lifting lemma)

Let `H` have clique-width at most `k`, let `p` be a vertex, `A`, `B` vertex sets with no edge
between them, `p` adjacent to every vertex of `A ∪ B`, and for each `x ∈ A` (resp. `B`) a vertex
`g x` not adjacent to `p` whose neighbors in `A` (resp. `B`) are exactly `x`. Then `H[A]` or
`H[B]` has clique-width at most `k - 1` (`spine_theorem`).

Nodes of an expression are handled semantically: a node is a subexpression `s` with an injective
map `ι : s.V → W` into the root vertex set and a graph `R` on labels (the joins above the node),
subject to `IsNode`. `Below P s ι` says that `P` holds at every node of the subtree at `(s, ι)`.

S1. `IsNode` and its passage to children; the cross-pair and exterior-twin facts.
S2. `compile`: if at every node the vertices of `D` use at most `d` labels, `H[D]` has a
  `d`-expression.
S3. `sat_relabel_of_sat` (private guards) and `notSat_all`: non-saturation on the spine of `p`
  gives non-saturation everywhere.
S4. `spine_choice`: one of `A`, `B` is unsaturated on the spine of `p`.
S5. `spine_theorem`.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace Lax334601Proofs.CliqueWidth

open SimpleGraph Set

variable {k : ℕ} {W : Type*}

/-! The helpers of the proof are in the namespace `Spine`; only `spine_theorem` is used
elsewhere. -/

namespace Spine

/-! ### S1. Nodes -/

/-- The labels, at the node `s`, of the vertices of `s` that `ι` maps into `D`. -/
def occ (s : Expr k) (ι : s.V → W) (D : Set W) : Set (Fin k) := s.label '' (ι ⁻¹' D)

/-- `(s, ι)` is a node of an expression whose graph is `Γ`, with `R` the graph on labels that the
joins above the node add between the vertices of the node. -/
structure IsNode (Γ : SimpleGraph W) (s : Expr k) (ι : s.V → W) (R : SimpleGraph (Fin k)) :
    Prop where
  inj : Function.Injective ι
  adj_in : ∀ x y, Γ.Adj (ι x) (ι y) ↔ s.graph.Adj x y ∨ R.Adj (s.label x) (s.label y)
  adj_out : ∀ x y, s.label x = s.label y → ∀ w, w ∉ range ι →
    (Γ.Adj (ι x) w ↔ Γ.Adj (ι y) w)

/-- `P` holds at every node of the subtree of `s` (nodes given by their maps into `W`). -/
def Below (P : (s : Expr k) → (s.V → W) → Prop) : (s : Expr k) → (s.V → W) → Prop
  | .vertex i, ι => P (.vertex i) ι
  | .union e f, ι => P (.union e f) ι ∧ Below P e (ι ∘ Sum.inl) ∧ Below P f (ι ∘ Sum.inr)
  | .join i j h e, ι => P (.join i j h e) ι ∧ Below P e ι
  | .relabel i j e, ι => P (.relabel i j e) ι ∧ Below P e ι

variable {Γ : SimpleGraph W} {R : SimpleGraph (Fin k)}

theorem Below.head {P : (s : Expr k) → (s.V → W) → Prop} {s : Expr k} {ι : s.V → W}
    (h : Below P s ι) : P s ι := by
  cases s <;> simp only [Below] at h <;> first | exact h | exact h.1

theorem Below.mono {P Q : (s : Expr k) → (s.V → W) → Prop} (hPQ : ∀ s ι, P s ι → Q s ι)
    {s : Expr k} {ι : s.V → W} (h : Below P s ι) : Below Q s ι := by
  induction s with
  | vertex i => exact hPQ _ _ h
  | union e f ihe ihf => exact ⟨hPQ _ _ h.1, ihe h.2.1, ihf h.2.2⟩
  | join i j hij e ih => exact ⟨hPQ _ _ h.1, ih h.2⟩
  | relabel i j e ih => exact ⟨hPQ _ _ h.1, ih h.2⟩

theorem IsNode.unionL {e f : Expr k} {ι : (Expr.union e f).V → W}
    (h : IsNode Γ (.union e f) ι R) : IsNode Γ e (ι ∘ Sum.inl) R where
  inj := h.inj.comp Sum.inl_injective
  adj_in x y := h.adj_in (.inl x) (.inl y)
  adj_out x y hxy w hw := by
    by_cases hw' : w ∈ range ι
    · obtain ⟨u | u, rfl⟩ := hw'
      · exact absurd ⟨u, rfl⟩ hw
      · change Γ.Adj (ι (.inl x)) (ι (.inr u)) ↔ Γ.Adj (ι (.inl y)) (ι (.inr u))
        rw [h.adj_in, h.adj_in]
        simp [Expr.graph, Expr.label, hxy]
    · exact h.adj_out (.inl x) (.inl y) hxy w hw'

theorem IsNode.unionR {e f : Expr k} {ι : (Expr.union e f).V → W}
    (h : IsNode Γ (.union e f) ι R) : IsNode Γ f (ι ∘ Sum.inr) R where
  inj := h.inj.comp Sum.inr_injective
  adj_in x y := h.adj_in (.inr x) (.inr y)
  adj_out x y hxy w hw := by
    by_cases hw' : w ∈ range ι
    · obtain ⟨u | u, rfl⟩ := hw'
      · change Γ.Adj (ι (.inr x)) (ι (.inl u)) ↔ Γ.Adj (ι (.inr y)) (ι (.inl u))
        rw [h.adj_in, h.adj_in]
        simp [Expr.graph, Expr.label, hxy]
      · exact absurd ⟨u, rfl⟩ hw
    · exact h.adj_out (.inr x) (.inr y) hxy w hw'

theorem IsNode.join {i j : Fin k} {hij : i ≠ j} {e : Expr k} {ι : e.V → W}
    (h : IsNode Γ (.join i j hij e) ι R) :
    IsNode Γ e ι (R ⊔ fromRel fun a b => a = i ∧ b = j) where
  inj := h.inj
  adj_in x y := by
    rw [h.adj_in]
    change (e.graph ⊔ fromRel fun u v => e.label u = i ∧ e.label v = j).Adj x y ∨
        R.Adj (e.label x) (e.label y) ↔ _
    simp only [sup_adj, fromRel_adj, ne_eq]
    constructor
    · rintro ((h1 | ⟨-, h2⟩) | h3)
      · exact Or.inl h1
      · refine Or.inr (Or.inr ⟨?_, h2⟩)
        rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> [exact hij; exact hij.symm]
      · exact Or.inr (Or.inl h3)
    · rintro (h1 | h3 | ⟨hne, h2⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr h3
      · exact Or.inl (Or.inr ⟨fun hxy => hne (hxy ▸ rfl), h2⟩)
  adj_out := h.adj_out

theorem IsNode.relabel {i j : Fin k} {e : Expr k} {ι : e.V → W}
    (h : IsNode Γ (.relabel i j e) ι R) :
    IsNode Γ e ι (R.comap fun a => if a = i then j else a) where
  inj := h.inj
  adj_in x y := h.adj_in x y
  adj_out x y hxy w hw := h.adj_out x y (by simp only [Expr.label, hxy]) w hw

/-- Two vertices of a node with the same label there, not adjacent in the node, are not
adjacent in the root graph. -/
theorem IsNode.not_adj {s : Expr k} {ι : s.V → W} (h : IsNode Γ s ι R) {x y : s.V}
    (hl : s.label x = s.label y) (hxy : ¬ s.graph.Adj x y) : ¬ Γ.Adj (ι x) (ι y) := by
  rw [h.adj_in, hl]
  exact fun h' => h'.elim hxy (R.loopless.irrefl _)

/-- `P` holds at every node below `(s, ι)` if it holds at every node whose vertices are among
those of `(s, ι)`. -/
theorem Below.of_node {P : (s : Expr k) → (s.V → W) → Prop} :
    ∀ (s : Expr k) (ι : s.V → W) (R : SimpleGraph (Fin k)), IsNode Γ s ι R →
    (∀ (s' : Expr k) (ι' : s'.V → W) (R' : SimpleGraph (Fin k)), IsNode Γ s' ι' R' →
      range ι' ⊆ range ι → P s' ι') → Below P s ι := by
  intro s
  induction s with
  | vertex i => exact fun ι R hN hP => hP _ _ _ hN subset_rfl
  | union e f ihe ihf =>
    intro ι R hN hP
    refine ⟨hP _ _ _ hN subset_rfl, ihe _ _ hN.unionL fun s' ι' R' hN' hs => ?_,
      ihf _ _ hN.unionR fun s' ι' R' hN' hs => ?_⟩
    · exact hP s' ι' R' hN' (hs.trans (range_comp_subset_range _ _))
    · exact hP s' ι' R' hN' (hs.trans (range_comp_subset_range _ _))
  | join i j hij e ih =>
    exact fun ι R hN hP => ⟨hP _ _ _ hN subset_rfl, ih _ _ hN.join hP⟩
  | relabel i j e ih =>
    exact fun ι R hN hP => ⟨hP _ _ _ hN subset_rfl, ih _ _ hN.relabel hP⟩

/-! ### Counting labels -/

theorem ncard_le_pred_of_ne_univ {S : Set (Fin k)} (h : S ≠ univ) : S.ncard ≤ k - 1 := by
  have := ncard_lt_ncard (ssubset_univ_iff.mpr h)
  rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  omega

theorem eq_univ_of_le_ncard {S : Set (Fin k)} (h : k ≤ S.ncard) : S = univ := by
  refine eq_of_subset_of_ncard_le (subset_univ _) ?_
  rwa [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem exists_injOn_fin {d : ℕ} {S : Set (Fin k)} (hS : S.Nonempty) (hd : S.ncard ≤ d) :
    ∃ f : Fin k → Fin d, InjOn f S := by
  classical
  obtain ⟨a, ha⟩ := hS
  obtain ⟨φ⟩ : Nonempty (S ↪ Fin d) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hd
  refine ⟨fun b => if h : b ∈ S then φ ⟨b, h⟩ else φ ⟨a, ha⟩, fun x hx y hy hxy => ?_⟩
  simp only [hx, hy, dite_true] at hxy
  exact congrArg Subtype.val (φ.injective hxy)

theorem occ_unionL_subset {e f : Expr k} (ι : (Expr.union e f).V → W) (D : Set W) :
    occ e (ι ∘ Sum.inl) D ⊆ occ (.union e f) ι D := by
  rintro a ⟨x, hx, rfl⟩
  exact ⟨.inl x, hx, rfl⟩

theorem occ_unionR_subset {e f : Expr k} (ι : (Expr.union e f).V → W) (D : Set W) :
    occ f (ι ∘ Sum.inr) D ⊆ occ (.union e f) ι D := by
  rintro a ⟨x, hx, rfl⟩
  exact ⟨.inr x, hx, rfl⟩

theorem occ_relabel {i j : Fin k} {e : Expr k} (ι : e.V → W) (D : Set W) :
    occ (.relabel i j e) ι D = (fun a => if a = i then j else a) '' occ e ι D := by
  rw [occ, occ, image_image]
  rfl

/-! ### S2. Compilation to fewer labels -/

/-- S2. If at every node below `(s, ι)` the vertices mapped into `D` use at most `d` labels, then
the subgraph of `s` induced by those vertices is realized by a `d`-expression, with labels `f`
applied to the labels of `s`, for every `f` injective on the labels used. -/
theorem compile {d : ℕ} (D : Set W) (s : Expr k) : ∀ (ι : s.V → W),
    Below (fun s ι => (occ s ι D).ncard ≤ d) s ι → (ι ⁻¹' D).Nonempty →
    ∀ f : Fin k → Fin d, InjOn f (occ s ι D) →
    LCWLe d (s.graph.induce (ι ⁻¹' D)) (fun v => f (s.label v)) := by
  induction s with
  | vertex i =>
    intro ι _ hne f _
    have : Nonempty (ι ⁻¹' D) := hne.to_subtype
    exact LCWLe.vertex _ _
  | union e g ihe ihg =>
    intro ι hB hne f hf
    exact LCWLe.induce_sum hne
      (fun h1 => ihe (ι ∘ Sum.inl) hB.2.1 h1 f (hf.mono (occ_unionL_subset ι D)))
      (fun h2 => ihg (ι ∘ Sum.inr) hB.2.2 h2 f (hf.mono (occ_unionR_subset ι D)))
  | join i j hij e ih =>
    intro ι hB hne f hf
    have hc := ih ι hB.2 hne f hf
    by_cases hij' : i ∈ occ e ι D ∧ j ∈ occ e ι D
    · have hfij : f i ≠ f j := fun h' => hij (hf hij'.1 hij'.2 h')
      have key : ∀ (u : ι ⁻¹' D) (a : Fin k), a ∈ occ e ι D →
          (f (e.label u) = f a ↔ e.label u = a) := fun u a ha =>
        ⟨fun h' => hf ⟨u, u.property, rfl⟩ ha h', fun h' => by rw [h']⟩
      refine (hc.join (f i) (f j) hfij).of_eq ?_ fun _ => rfl
      ext u v
      simp only [Expr.graph, sup_adj, fromRel_adj, comap_adj, Function.Embedding.coe_subtype,
        key u i hij'.1, key u j hij'.2, key v i hij'.1, key v j hij'.2, ne_eq, Subtype.ext_iff]
    · refine hc.of_eq ?_ fun _ => rfl
      ext u v
      simp only [Expr.graph, sup_adj, fromRel_adj, comap_adj, Function.Embedding.coe_subtype]
      constructor
      · exact Or.inl
      · rintro (h' | ⟨-, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩)
        · exact h'
        · exact absurd ⟨⟨u, u.property, h3⟩, ⟨v, v.property, h4⟩⟩ hij'
        · exact absurd ⟨⟨v, v.property, h3⟩, ⟨u, u.property, h4⟩⟩ hij'
  | relabel i j e ih =>
    intro ι hB hne f _
    obtain ⟨x, hx⟩ := hne
    have : Nonempty (Fin k) := ⟨e.label x⟩
    obtain ⟨f', hf'⟩ := exists_injOn_fin (S := occ e ι D) ⟨_, x, hx, rfl⟩ hB.2.head
    have hc := (ih ι hB.2 ⟨x, hx⟩ f' hf').comp
      (fun b => f ((fun a => if a = i then j else a) (Function.invFunOn f' (occ e ι D) b)))
    refine hc.of_eq rfl fun v => ?_
    simp only [Function.comp_apply]
    rw [hf'.leftInvOn_invFunOn ⟨v, v.property, rfl⟩]
    rfl

/-! ### S3. Private guards -/

section Guards

variable {p : W} {D : Set W} {g : W → W}

/-- S3. A saturated node without `p` stays saturated through a relabeling above it, when every
vertex `x` of `D` has a private guard `g x`. -/
theorem sat_relabel_of_sat (hpD : ∀ x ∈ D, Γ.Adj p x) (hgp : ∀ x ∈ D, ¬ Γ.Adj p (g x))
    (hg : ∀ x ∈ D, ∀ y ∈ D, Γ.Adj (g x) y ↔ y = x)
    {i j : Fin k} {e : Expr k} {ι : e.V → W}
    (hN : IsNode Γ (.relabel i j e) ι R) (hp : p ∉ range ι)
    (hS : occ e ι D = univ) : occ (.relabel i j e) ι D = univ := by
  have hNe := hN.relabel
  have hall : ∀ u, Γ.Adj (ι u) p := by
    intro u
    obtain ⟨y, hy, hyl⟩ : e.label u ∈ occ e ι D := hS ▸ mem_univ _
    exact (hNe.adj_out y u hyl p hp).mp (hpD _ hy).symm
  have hgout : ∀ x, ι x ∈ D → g (ι x) ∉ range ι := by
    rintro x hx ⟨u, hu⟩
    exact hgp _ hx (hu ▸ (hall u).symm)
  have hinj : InjOn (Expr.relabel i j e).label (ι ⁻¹' D) := by
    intro x hx y hy hxy
    have h1 := (hN.adj_out x y hxy (g (ι x)) (hgout x hx)).mp ((hg _ hx _ hx).mpr rfl).symm
    exact hN.inj ((hg _ hx _ hy).mp h1.symm).symm
  apply eq_univ_of_le_ncard
  rw [occ, hinj.ncard_image]
  calc k = (occ e ι D).ncard := by
        rw [hS, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    _ ≤ (ι ⁻¹' D).ncard := ncard_image_le

/-- S3. Non-saturation on the spine of `p` and at `(s, ι)` gives non-saturation at every node
below. -/
theorem notSat_all (hpD : ∀ x ∈ D, Γ.Adj p x) (hgp : ∀ x ∈ D, ¬ Γ.Adj p (g x))
    (hg : ∀ x ∈ D, ∀ y ∈ D, Γ.Adj (g x) y ↔ y = x) (s : Expr k) :
    ∀ (ι : s.V → W) (R : SimpleGraph (Fin k)), IsNode Γ s ι R →
    Below (fun s ι => p ∈ range ι → occ s ι D ≠ univ) s ι → occ s ι D ≠ univ →
    Below (fun s ι => occ s ι D ≠ univ) s ι := by
  induction s with
  | vertex i => exact fun _ _ _ _ hne => hne
  | union e f ihe ihf =>
    intro ι R hN hB hne
    refine ⟨hne, ihe _ _ hN.unionL hB.2.1 fun hS => hne ?_,
      ihf _ _ hN.unionR hB.2.2 fun hS => hne ?_⟩
    · exact eq_univ_of_univ_subset (hS ▸ occ_unionL_subset ι D)
    · exact eq_univ_of_univ_subset (hS ▸ occ_unionR_subset ι D)
  | join i j hij e ih =>
    exact fun ι R hN hB hne => ⟨hne, ih _ _ hN.join hB.2 hne⟩
  | relabel i j e ih =>
    intro ι R hN hB hne
    refine ⟨hne, ih _ _ hN.relabel hB.2 ?_⟩
    by_cases hp : p ∈ range ι
    · exact hB.2.head hp
    · exact fun hS => hne (sat_relabel_of_sat hpD hgp hg hN hp hS)

end Guards

/-! ### S4. Choice on the spine -/

section Choice

variable {p z : W} {D : Set W}

/-- Below a node that misses `p`, the condition "if `p` is in the node then ..." is vacuous. -/
theorem below_vacuous {Q : (s : Expr k) → (s.V → W) → Prop} {s : Expr k} {ι : s.V → W}
    (hN : IsNode Γ s ι R) (hp : p ∉ range ι) : Below (fun s ι => p ∈ range ι → Q s ι) s ι :=
  Below.of_node s ι R hN fun _ _ _ _ hs hp' => absurd (hs hp') hp

/-- A vertex `z` outside a node that sees `p` and no vertex of `D` separates the label of `p`
from the labels of `D` at the node. -/
theorem notSat_of_ext {s : Expr k} {ι : s.V → W} (hN : IsNode Γ s ι R)
    (hpz : Γ.Adj p z) (hDz : ∀ x ∈ D, ¬ Γ.Adj x z) (hz : z ∉ range ι) (hp : p ∈ range ι) :
    occ s ι D ≠ univ := by
  obtain ⟨xp, rfl⟩ := hp
  intro hS
  obtain ⟨x, hx, hl⟩ : s.label xp ∈ occ s ι D := hS ▸ mem_univ _
  exact hDz _ hx ((hN.adj_out x xp hl z hz).mpr hpz)

/-- Below a node that misses `z`, every node on the spine of `p` is unsaturated for `D`. -/
theorem below_of_ext {s : Expr k} {ι : s.V → W} (hN : IsNode Γ s ι R)
    (hpz : Γ.Adj p z) (hDz : ∀ x ∈ D, ¬ Γ.Adj x z) (hz : z ∉ range ι) :
    Below (fun s ι => p ∈ range ι → occ s ι D ≠ univ) s ι :=
  Below.of_node s ι R hN fun _ _ _ hN' hs =>
    notSat_of_ext hN' hpz hDz fun hz' => hz (hs hz')

/-- The union where the left part, containing `p`, misses `z`. -/
theorem split_left (hpz : Γ.Adj p z) (hDz : ∀ x ∈ D, ¬ Γ.Adj x z)
    (hpD : ∀ x ∈ D, Γ.Adj p x) {e f : Expr k} {ι : (Expr.union e f).V → W}
    (hN : IsNode Γ (.union e f) ι R) {xp : e.V} (hxp : ι (.inl xp) = p)
    (hz : z ∉ range (ι ∘ Sum.inl)) :
    Below (fun s ι => p ∈ range ι → occ s ι D ≠ univ) (.union e f) ι := by
  refine ⟨fun _ hS => ?_, below_of_ext hN.unionL hpz hDz hz,
    below_vacuous hN.unionR ?_⟩
  · obtain ⟨u, hu, hl⟩ : e.label xp ∈ occ (.union e f) ι D := hS ▸ mem_univ _
    rcases u with x | y
    · refine hDz _ hu ((hN.unionL.adj_out x xp hl z hz).mpr ?_)
      rw [Function.comp_apply, hxp]
      exact hpz
    · refine hN.not_adj (x := .inl xp) (y := .inr y) hl.symm (by simp [Expr.graph]) ?_
      rw [hxp]
      exact hpD _ hu
  · rintro ⟨y, hy⟩
    exact Sum.inl_ne_inr (hN.inj (hxp.trans hy.symm))

/-- The union where the right part, containing `p`, misses `z`. -/
theorem split_right (hpz : Γ.Adj p z) (hDz : ∀ x ∈ D, ¬ Γ.Adj x z)
    (hpD : ∀ x ∈ D, Γ.Adj p x) {e f : Expr k} {ι : (Expr.union e f).V → W}
    (hN : IsNode Γ (.union e f) ι R) {xp : f.V} (hxp : ι (.inr xp) = p)
    (hz : z ∉ range (ι ∘ Sum.inr)) :
    Below (fun s ι => p ∈ range ι → occ s ι D ≠ univ) (.union e f) ι := by
  refine ⟨fun _ hS => ?_, below_vacuous hN.unionL ?_,
    below_of_ext hN.unionR hpz hDz hz⟩
  · obtain ⟨u, hu, hl⟩ : f.label xp ∈ occ (.union e f) ι D := hS ▸ mem_univ _
    rcases u with y | x
    · refine hN.not_adj (x := .inr xp) (y := .inl y) hl.symm (by simp [Expr.graph]) ?_
      rw [hxp]
      exact hpD _ hu
    · refine hDz _ hu ((hN.unionR.adj_out x xp hl z hz).mpr ?_)
      rw [Function.comp_apply, hxp]
      exact hpz
  · rintro ⟨y, hy⟩
    exact Sum.inr_ne_inl (hN.inj (hxp.trans hy.symm))

/-- Saturation at a relabeling node gives saturation below it (same vertices). -/
theorem sat_of_sat_relabel {i j : Fin k} {e : Expr k} {ι : e.V → W}
    (hS : occ (.relabel i j e) ι D = univ) : occ e ι D = univ := by
  apply eq_univ_of_le_ncard
  calc k = (occ (.relabel i j e) ι D).ncard := by
        rw [hS, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    _ ≤ _ := by rw [occ_relabel]; exact ncard_image_le

end Choice

/-- S4. One of `A`, `B` is unsaturated at every node of the spine of `p`. -/
theorem spine_choice {p : W} {A B : Set W} (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ Γ.Adj a b)
    (hpA : ∀ a ∈ A, Γ.Adj p a) (hpB : ∀ b ∈ B, Γ.Adj p b) (hA : A.Nonempty) (s : Expr k) :
    ∀ (ι : s.V → W) (R : SimpleGraph (Fin k)), IsNode Γ s ι R → p ∈ range ι → A ⊆ range ι →
    B ⊆ range ι → ∃ D, (D = A ∨ D = B) ∧
      Below (fun s ι => p ∈ range ι → occ s ι D ≠ univ) s ι := by
  -- the set (`A` or `B`) that misses a vertex `z` of the other one
  have choose : ∀ z ∈ A ∪ B, ∃ D, (D = A ∨ D = B) ∧ Γ.Adj p z ∧ (∀ x ∈ D, Γ.Adj p x) ∧
      ∀ x ∈ D, ¬ Γ.Adj x z := by
    rintro z (hz | hz)
    · exact ⟨B, Or.inr rfl, hpA z hz, hpB, fun x hx h => hAB z hz x hx h.symm⟩
    · exact ⟨A, Or.inl rfl, hpB z hz, hpA, fun x hx h => hAB x hx z hz h⟩
  induction s with
  | vertex i =>
    intro ι R _ hp hcA _
    obtain ⟨a, ha⟩ := hA
    obtain ⟨u, rfl⟩ := hcA ha
    obtain ⟨u', rfl⟩ := hp
    exact absurd (hpA _ ha) (by rw [Subsingleton.elim u' u]; exact Γ.loopless.irrefl _)
  | union e f ihe ihf =>
    intro ι R hN hp hcA hcB
    obtain ⟨xp | xp, hxp⟩ := hp
    · by_cases hc : A ⊆ range (ι ∘ Sum.inl) ∧ B ⊆ range (ι ∘ Sum.inl)
      · obtain ⟨D, hD, hBe⟩ := ihe _ _ hN.unionL ⟨xp, hxp⟩ hc.1 hc.2
        refine ⟨D, hD, fun _ hS => hBe.head ⟨xp, hxp⟩ (eq_univ_of_univ_subset ?_),
          hBe, below_vacuous hN.unionR ?_⟩
        · rw [← hS]
          rintro a ⟨x | y, hx, rfl⟩
          · exact ⟨x, hx, rfl⟩
          · obtain ⟨x, hx'⟩ : ι (.inr y) ∈ range (ι ∘ Sum.inl) := by
              rcases hD with rfl | rfl
              exacts [hc.1 hx, hc.2 hx]
            exact absurd (hN.inj hx') Sum.inl_ne_inr
        · rintro ⟨y, hy⟩
          exact Sum.inl_ne_inr (hN.inj (hxp.trans hy.symm))
      · obtain ⟨z, hzAB, hz⟩ : ∃ z ∈ A ∪ B, z ∉ range (ι ∘ Sum.inl) := by
          by_contra hcon
          push Not at hcon
          exact hc ⟨fun x hx => hcon x (Or.inl hx), fun x hx => hcon x (Or.inr hx)⟩
        obtain ⟨D, hD, hpz, hpD, hDz⟩ := choose z hzAB
        exact ⟨D, hD, split_left hpz hDz hpD hN hxp hz⟩
    · by_cases hc : A ⊆ range (ι ∘ Sum.inr) ∧ B ⊆ range (ι ∘ Sum.inr)
      · obtain ⟨D, hD, hBf⟩ := ihf _ _ hN.unionR ⟨xp, hxp⟩ hc.1 hc.2
        refine ⟨D, hD, fun _ hS => hBf.head ⟨xp, hxp⟩ (eq_univ_of_univ_subset ?_),
          below_vacuous hN.unionL ?_, hBf⟩
        · rw [← hS]
          rintro a ⟨y | x, hx, rfl⟩
          · obtain ⟨x, hx'⟩ : ι (.inl y) ∈ range (ι ∘ Sum.inr) := by
              rcases hD with rfl | rfl
              exacts [hc.1 hx, hc.2 hx]
            exact absurd (hN.inj hx') Sum.inr_ne_inl
          · exact ⟨x, hx, rfl⟩
        · rintro ⟨y, hy⟩
          exact Sum.inr_ne_inl (hN.inj (hxp.trans hy.symm))
      · obtain ⟨z, hzAB, hz⟩ : ∃ z ∈ A ∪ B, z ∉ range (ι ∘ Sum.inr) := by
          by_contra hcon
          push Not at hcon
          exact hc ⟨fun x hx => hcon x (Or.inl hx), fun x hx => hcon x (Or.inr hx)⟩
        obtain ⟨D, hD, hpz, hpD, hDz⟩ := choose z hzAB
        exact ⟨D, hD, split_right hpz hDz hpD hN hxp hz⟩
  | join i j hij e ih =>
    intro ι R hN hp hcA hcB
    obtain ⟨D, hD, hBe⟩ := ih _ _ hN.join hp hcA hcB
    exact ⟨D, hD, fun _ => hBe.head hp, hBe⟩
  | relabel i j e ih =>
    intro ι R hN hp hcA hcB
    obtain ⟨D, hD, hBe⟩ := ih _ _ hN.relabel hp hcA hcB
    exact ⟨D, hD, fun _ hS => hBe.head hp (sat_of_sat_relabel hS), hBe⟩

end Spine

open Spine

/-! ### S5. The spine theorem -/

/-- The spine theorem. -/
theorem spine_theorem {H : SimpleGraph W} (hH : CWLe k H) (p : W) (A B : Set W)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b)
    (hpA : ∀ a ∈ A, H.Adj p a) (hpB : ∀ b ∈ B, H.Adj p b) (g : W → W)
    (hgA : ∀ x ∈ A, ¬ H.Adj p (g x) ∧ ∀ y ∈ A, (H.Adj (g x) y ↔ y = x))
    (hgB : ∀ x ∈ B, ¬ H.Adj p (g x) ∧ ∀ y ∈ B, (H.Adj (g x) y ↔ y = x)) :
    CWLe (k - 1) (H.induce A) ∨ CWLe (k - 1) (H.induce B) := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · exact Or.inl (Or.inl (isEmpty_coe_sort.mpr hA))
  rcases hH with hW | ⟨e, ⟨φ⟩⟩
  · exact (hW.false p).elim
  have hsurj : ∀ w, w ∈ range φ := fun w => ⟨φ.symm w, φ.apply_symm_apply w⟩
  have hN0 : IsNode H e φ ⊥ :=
    { inj := φ.injective
      adj_in := fun x y => by simp [φ.map_adj_iff]
      adj_out := fun _ _ _ w hw => absurd (hsurj w) hw }
  have key : ∀ D, (∀ x ∈ D, H.Adj p x) →
      (∀ x ∈ D, ¬ H.Adj p (g x) ∧ ∀ y ∈ D, (H.Adj (g x) y ↔ y = x)) →
      Below (fun s ι => p ∈ range ι → occ s ι D ≠ univ) e φ → CWLe (k - 1) (H.induce D) := by
    intro D hpD hgD hB
    have hall := notSat_all hpD (fun x hx => (hgD x hx).1) (fun x hx => (hgD x hx).2) e φ ⊥ hN0
      hB (hB.head (hsurj p))
    have hbnd := hall.mono fun _ _ h => ncard_le_pred_of_ne_univ h
    rcases (φ ⁻¹' D).eq_empty_or_nonempty with he | ⟨x, hx⟩
    · refine Or.inl ⟨fun ⟨w, hw⟩ => ?_⟩
      have : φ.symm w ∈ φ ⁻¹' D := by simpa using hw
      rw [he] at this
      exact this
    · obtain ⟨f, hf⟩ := exists_injOn_fin (S := occ e φ D) ⟨_, x, hx, rfl⟩ hbnd.head
      have hl := compile D e φ hbnd ⟨x, hx⟩ f hf
      let ψ : e.graph.induce (φ ⁻¹' D) ≃g H.induce D :=
        { toEquiv := φ.toEquiv.subtypeEquiv fun _ => Iff.rfl
          map_rel_iff' := fun {a b} => by simp [φ.map_adj_iff] }
      exact ((CWLe_iff_isEmpty_or_LCWLe _).mpr (Or.inr ⟨_, hl⟩)).of_iso ψ
  obtain ⟨D, hD, hBs⟩ := spine_choice hAB hpA hpB hA e φ ⊥ hN0 (hsurj p)
    (fun w _ => hsurj w) (fun w _ => hsurj w)
  rcases hD with rfl | rfl
  · exact Or.inl (key _ hpA hgA hBs)
  · exact Or.inr (key _ hpB hgB hBs)

end Lax334601Proofs.CliqueWidth
