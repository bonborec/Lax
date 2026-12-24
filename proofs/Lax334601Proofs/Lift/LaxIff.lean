/-
Adapted from LeanCompare/LaxIff.lean in Stefan Szeider's comparison of clique-width
formalizations, MIT License, Copyright (c) 2026 Stefan Szeider.
Changes: the copied Lax definitions are replaced by the registered `Lax271696.CliqueExpr`,
names are moved to the local namespace, and the statements about `n = 0` are omitted.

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
import Lax271696.CliqueExpr
import Lax334601Proofs.Lift.Defs

/-!
# The Lax Lean Archive's `ValidFor` witnesses versus our `CWLe`

For a graph `G` on `Fin n`:
* `lax_iff`: if `0 < n`, then `(∃ e : Expr n k, ValidFor e G) ↔ CWLe k G`.
-/

open SimpleGraph Lax271696.CliqueExpr

namespace Lax334601Proofs.LaxIff

variable {n k : ℕ}

/-! ### Facts about the copied Lax definitions -/

theorem mem_verts_iff : ∀ (e : Lax271696.CliqueExpr.Expr n k) (v : Fin n),
    v ∈ verts e ↔ v ∈ leafIds e
  | .leaf w l, v => by simp [verts, leafIds]
  | .union e₁ e₂, v => by simp [verts, leafIds, mem_verts_iff e₁, mem_verts_iff e₂]
  | .addEdges _ _ e, v => mem_verts_iff e v
  | .relabel _ _ e, v => mem_verts_iff e v

theorem cls_subset : ∀ (e : Lax271696.CliqueExpr.Expr n k) (i : Fin k), cls e i ⊆ verts e
  | .leaf w l, i => by
      unfold cls verts
      split_ifs
      · exact subset_rfl
      · exact Finset.empty_subset _
  | .union e₁ e₂, i => Finset.union_subset_union (cls_subset e₁ i) (cls_subset e₂ i)
  | .addEdges _ _ e, i => cls_subset e i
  | .relabel a b e, t => by
      unfold cls verts
      split_ifs
      · exact Finset.union_subset (cls_subset e a) (cls_subset e b)
      · exact Finset.empty_subset _
      · exact cls_subset e t

theorem adj_mem : ∀ (e : Lax271696.CliqueExpr.Expr n k) {u v : Fin n},
    (graph e).Adj u v → u ∈ verts e ∧ v ∈ verts e
  | .leaf _ _, _, _, h => h.elim
  | .union e₁ e₂, u, v, h => by
      simp only [graph, sup_adj] at h
      simp only [verts, Finset.mem_union]
      rcases h with h | h
      · exact ⟨Or.inl (adj_mem e₁ h).1, Or.inl (adj_mem e₁ h).2⟩
      · exact ⟨Or.inr (adj_mem e₂ h).1, Or.inr (adj_mem e₂ h).2⟩
  | .addEdges i j e, u, v, h => by
      simp only [graph, sup_adj, fromRel_adj] at h
      change u ∈ verts e ∧ v ∈ verts e
      rcases h with h | ⟨_, h | h⟩
      · exact adj_mem e h
      · exact ⟨cls_subset e i h.1, cls_subset e j h.2⟩
      · exact ⟨cls_subset e j h.2, cls_subset e i h.1⟩
  | .relabel _ _ e, _, _, h => adj_mem e h

/-- The label classes after `relabel a b`, for a vertex whose label before is `L`. -/
theorem mem_cls_relabel (e : Lax271696.CliqueExpr.Expr n k) (a b t : Fin k) (w : Fin n) (L : Fin k)
    (h : ∀ s, w ∈ cls e s ↔ L = s) :
    w ∈ cls (.relabel a b e) t ↔ (if L = a then b else L) = t := by
  simp only [cls]
  by_cases htb : t = b
  · subst htb
    simp only [ite_true, Finset.mem_union, h]
    by_cases hLa : L = a <;> simp [hLa]
  · simp only [htb, ↓reduceIte]
    by_cases hta : t = a
    · subst hta
      simp only [ite_true, Finset.notMem_empty, false_iff]
      split_ifs with hLa
      · exact fun h' => htb h'.symm
      · exact hLa
    · simp only [hta, ↓reduceIte, h]
      split_ifs with hLa
      · subst hLa
        exact ⟨fun h' => (hta h'.symm).elim, fun h' => (htb h'.symm).elim⟩
      · exact Iff.rfl

theorem mem_cls_leaf (v : Fin n) (l i : Fin k) : v ∈ cls (.leaf v l) i ↔ l = i := by
  simp only [cls]
  split_ifs with h
  · subst h
    simp
  · simp only [Finset.notMem_empty, false_iff]
    exact fun h' => h h'.symm

theorem not_adj_inl_inr {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) (a : α) (b : β) :
    ¬ (G ⊕g H).Adj (Sum.inl a) (Sum.inr b) := by
  simp

theorem not_adj_inr_inl {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β) (a : β) (b : α) :
    ¬ (G ⊕g H).Adj (Sum.inr a) (Sum.inl b) := by
  simp

/-- The edges added by `addEdges a b` (Lax) and by `join a b` (ours) agree along an injective
map `ι` that translates the label classes. -/
theorem join_adj_iff {W : Type} (G₀ : SimpleGraph (Fin n)) (H : SimpleGraph W) (C : Fin k →
    Finset (Fin n)) (lab : W → Fin k) (ι : W → Fin n) (hι : Function.Injective ι)
    (hl : ∀ x s, ι x ∈ C s ↔ lab x = s) (ha : ∀ x y, G₀.Adj (ι x) (ι y) ↔ H.Adj x y)
    (a b : Fin k) (x y : W) :
    (G₀ ⊔ fromRel fun u v => u ∈ C a ∧ v ∈ C b).Adj (ι x) (ι y) ↔
      (H ⊔ fromRel fun u v => lab u = a ∧ lab v = b).Adj x y := by
  simp only [sup_adj, fromRel_adj, ha, hl, ne_eq, hι.eq_iff]

/-! ### From a valid Lax expression to one of ours -/

/-- `SimL f e`: our expression `f` and the Lax expression `e` yield the same labeled graph, via
the bijection `φ` onto the vertex set of `e`. -/
structure SimL (f : Lax334601Proofs.CliqueWidth.Expr k) (e : Lax271696.CliqueExpr.Expr n k) where
  /-- The vertex bijection. -/
  φ : f.V ≃ {v // v ∈ verts e}
  /-- Label classes agree. -/
  label : ∀ x i, (φ x).val ∈ cls e i ↔ f.label x = i
  /-- Edges agree. -/
  adj : ∀ x y, (graph e).Adj (φ x).val (φ y).val ↔ f.graph.Adj x y

theorem ours_of_lax : ∀ e : Lax271696.CliqueExpr.Expr n k, (leafIds e).Nodup → opsOk e = true →
    ∃ f : Lax334601Proofs.CliqueWidth.Expr k, Nonempty (SimL f e)
  | .leaf v l, _, _ => by
      refine ⟨.vertex l, ⟨⟨⟨fun _ => ⟨v, by simp [verts]⟩, fun _ => (), fun _ => rfl,
        fun ⟨w, hw⟩ => Subtype.ext ?_⟩, fun x i => ?_, fun x y => ?_⟩⟩⟩
      · simp only [verts, Finset.mem_singleton] at hw
        exact hw.symm
      · change v ∈ cls (.leaf v l) i ↔ l = i
        exact mem_cls_leaf v l i
      · exact ⟨fun h => h.elim, fun h => h.elim⟩
  | .union e₁ e₂, hnd, hops => by
      simp only [leafIds, List.nodup_append] at hnd
      simp only [opsOk, Bool.and_eq_true] at hops
      obtain ⟨f₁, ⟨s₁⟩⟩ := ours_of_lax e₁ hnd.1 hops.1
      obtain ⟨f₂, ⟨s₂⟩⟩ := ours_of_lax e₂ hnd.2.1 hops.2
      have hdisj : Disjoint (verts e₁) (verts e₂) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        exact hnd.2.2 a ((mem_verts_iff e₁ a).1 ha) a ((mem_verts_iff e₂ a).1 hb) rfl
      have hn1 : ∀ x : f₁.V, ∀ i, (s₁.φ x).val ∉ cls e₂ i := fun x i h =>
        Finset.disjoint_left.1 hdisj (s₁.φ x).property (cls_subset e₂ i h)
      have hn2 : ∀ x : f₂.V, ∀ i, (s₂.φ x).val ∉ cls e₁ i := fun x i h =>
        Finset.disjoint_left.1 hdisj (cls_subset e₁ i h) (s₂.φ x).property
      have hg1 : ∀ x : f₁.V, ∀ u, ¬ (graph e₂).Adj (s₁.φ x).val u := fun x u h =>
        Finset.disjoint_left.1 hdisj (s₁.φ x).property (adj_mem e₂ h).1
      have hg2 : ∀ x : f₂.V, ∀ u, ¬ (graph e₁).Adj (s₂.φ x).val u := fun x u h =>
        Finset.disjoint_left.1 hdisj (adj_mem e₁ h).1 (s₂.φ x).property
      refine ⟨.union f₁ f₂, ⟨⟨(Equiv.sumCongr s₁.φ s₂.φ).trans
        (Equiv.Finset.union (verts e₁) (verts e₂) hdisj), ?_, ?_⟩⟩⟩
      · rintro (x | x) i
        · change (s₁.φ x).val ∈ cls e₁ i ∪ cls e₂ i ↔ f₁.label x = i
          rw [Finset.mem_union, ← s₁.label x i]
          exact ⟨fun h => h.resolve_right (hn1 x i), Or.inl⟩
        · change (s₂.φ x).val ∈ cls e₁ i ∪ cls e₂ i ↔ f₂.label x = i
          rw [Finset.mem_union, ← s₂.label x i]
          exact ⟨fun h => h.resolve_left (hn2 x i), Or.inr⟩
      · rintro (x | x) (y | y)
        · change (graph e₁ ⊔ graph e₂).Adj (s₁.φ x).val (s₁.φ y).val ↔
            (f₁.graph ⊕g f₂.graph).Adj _ _
          rw [sup_adj, sum_adj_inl, ← s₁.adj x y]
          exact ⟨fun h => h.resolve_right (hg1 x _), Or.inl⟩
        · change (graph e₁ ⊔ graph e₂).Adj (s₁.φ x).val (s₂.φ y).val ↔
            (f₁.graph ⊕g f₂.graph).Adj _ _
          refine ⟨fun h => ?_, fun h => (not_adj_inl_inr _ _ _ _ h).elim⟩
          rcases h with h | h
          · exact (hg2 y _ h.symm).elim
          · exact (hg1 x _ h).elim
        · change (graph e₁ ⊔ graph e₂).Adj (s₂.φ x).val (s₁.φ y).val ↔
            (f₁.graph ⊕g f₂.graph).Adj _ _
          refine ⟨fun h => ?_, fun h => (not_adj_inr_inl _ _ _ _ h).elim⟩
          rcases h with h | h
          · exact (hg2 x _ h).elim
          · exact (hg1 y _ h.symm).elim
        · change (graph e₁ ⊔ graph e₂).Adj (s₂.φ x).val (s₂.φ y).val ↔
            (f₁.graph ⊕g f₂.graph).Adj _ _
          rw [sup_adj, sum_adj_inr, ← s₂.adj x y]
          exact ⟨fun h => h.resolve_left (hg2 x _), Or.inr⟩
  | .addEdges a b e, hnd, hops => by
      simp only [opsOk, Bool.and_eq_true, bne_iff_ne] at hops
      obtain ⟨f, ⟨s⟩⟩ := ours_of_lax e hnd hops.2
      refine ⟨.join a b hops.1 f, ⟨⟨s.φ, fun x i => s.label x i, fun x y => ?_⟩⟩⟩
      exact join_adj_iff (graph e) f.graph (cls e) f.label (fun x => (s.φ x).val)
        (Subtype.val_injective.comp s.φ.injective) s.label s.adj a b x y
  | .relabel a b e, hnd, hops => by
      obtain ⟨f, ⟨s⟩⟩ := ours_of_lax e hnd hops
      refine ⟨.relabel a b f, ⟨⟨s.φ, fun x t => ?_, fun x y => s.adj x y⟩⟩⟩
      exact mem_cls_relabel e a b t (s.φ x).val (f.label x) (s.label x)

theorem cwle_of_lax {e : Lax271696.CliqueExpr.Expr n k} {G : SimpleGraph (Fin n)} (h : ValidFor e G) :
    Lax334601Proofs.CliqueWidth.CWLe k G := by
  obtain ⟨f, ⟨s⟩⟩ := ours_of_lax e h.nodup h.ops
  have hall : ∀ v, v ∈ verts e := fun v => by rw [h.verts_eq]; exact Finset.mem_univ v
  refine Or.inr ⟨f, ⟨⟨s.φ.trans (Equiv.subtypeUnivEquiv hall), fun {x y} => ?_⟩⟩⟩
  change G.Adj (s.φ x).val (s.φ y).val ↔ f.graph.Adj x y
  rw [← h.graph_eq]
  exact s.adj x y

/-! ### From one of our expressions to a valid Lax expression -/

theorem lax_of_ours : ∀ (f : Lax334601Proofs.CliqueWidth.Expr k) (ι : f.V → Fin n), Function.Injective ι →
    ∃ e : Lax271696.CliqueExpr.Expr n k, (leafIds e).Nodup ∧ opsOk e = true ∧
      (∀ v, v ∈ verts e ↔ ∃ x, ι x = v) ∧ (∀ x i, ι x ∈ cls e i ↔ f.label x = i) ∧
      (∀ x y, (graph e).Adj (ι x) (ι y) ↔ f.graph.Adj x y)
  | .vertex l, ι, _ => by
      refine ⟨.leaf (ι ()) l, by simp [leafIds], rfl, fun v => ?_, fun x i => ?_,
        fun x y => ⟨fun h => h.elim, fun h => h.elim⟩⟩
      · simp only [verts, Finset.mem_singleton]
        exact ⟨fun h => ⟨(), h.symm⟩, fun ⟨x, hx⟩ => hx ▸ rfl⟩
      · change ι x ∈ cls (.leaf (ι ()) l) i ↔ l = i
        exact mem_cls_leaf (ι ()) l i
  | .union f₁ f₂, ι, hι => by
      obtain ⟨e₁, nd₁, op₁, hv₁, hl₁, ha₁⟩ :=
        lax_of_ours f₁ (ι ∘ Sum.inl) (hι.comp Sum.inl_injective)
      obtain ⟨e₂, nd₂, op₂, hv₂, hl₂, ha₂⟩ :=
        lax_of_ours f₂ (ι ∘ Sum.inr) (hι.comp Sum.inr_injective)
      have hne : ∀ x y, ι (Sum.inl x) ≠ ι (Sum.inr y) := fun x y h =>
        Sum.inl_ne_inr (hι h)
      have hn1 : ∀ x u, u ∈ verts e₂ → ι (Sum.inl x) ≠ u := fun x u hu => by
        obtain ⟨y, rfl⟩ := (hv₂ u).1 hu
        exact hne x y
      have hn2 : ∀ x u, u ∈ verts e₁ → ι (Sum.inr x) ≠ u := fun x u hu => by
        obtain ⟨y, rfl⟩ := (hv₁ u).1 hu
        exact (hne y x).symm
      refine ⟨.union e₁ e₂, ?_, ?_, fun v => ?_, ?_, ?_⟩
      · simp only [leafIds, List.nodup_append]
        refine ⟨nd₁, nd₂, fun a ha b hb hab => ?_⟩
        obtain ⟨x, rfl⟩ := (hv₁ a).1 ((mem_verts_iff e₁ a).2 ha)
        obtain ⟨y, rfl⟩ := (hv₂ b).1 ((mem_verts_iff e₂ b).2 hb)
        exact hne x y hab
      · simp [opsOk, op₁, op₂]
      · simp only [verts, Finset.mem_union, hv₁, hv₂, Function.comp_apply]
        constructor
        · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
          · exact ⟨_, rfl⟩
          · exact ⟨_, rfl⟩
        · rintro ⟨x | x, rfl⟩
          · exact Or.inl ⟨x, rfl⟩
          · exact Or.inr ⟨x, rfl⟩
      · rintro (x | x) i
        · change ι (Sum.inl x) ∈ cls e₁ i ∪ cls e₂ i ↔ f₁.label x = i
          rw [Finset.mem_union, ← hl₁ x i]
          exact ⟨fun h => h.resolve_right fun h' => hn1 x _ (cls_subset e₂ i h') rfl, Or.inl⟩
        · change ι (Sum.inr x) ∈ cls e₁ i ∪ cls e₂ i ↔ f₂.label x = i
          rw [Finset.mem_union, ← hl₂ x i]
          exact ⟨fun h => h.resolve_left fun h' => hn2 x _ (cls_subset e₁ i h') rfl, Or.inr⟩
      · rintro (x | x) (y | y)
        · change (graph e₁ ⊔ graph e₂).Adj (ι (Sum.inl x)) (ι (Sum.inl y)) ↔
            (f₁.graph ⊕g f₂.graph).Adj _ _
          rw [sup_adj, sum_adj_inl, ← ha₁ x y]
          exact ⟨fun h => h.resolve_right fun h' => hn1 x _ (adj_mem e₂ h').1 rfl, Or.inl⟩
        · change (graph e₁ ⊔ graph e₂).Adj (ι (Sum.inl x)) (ι (Sum.inr y)) ↔
            (f₁.graph ⊕g f₂.graph).Adj _ _
          refine ⟨fun h => ?_, fun h => (not_adj_inl_inr _ _ _ _ h).elim⟩
          rcases h with h | h
          · exact (hn2 y _ (adj_mem e₁ h).2 rfl).elim
          · exact (hn1 x _ (adj_mem e₂ h).1 rfl).elim
        · change (graph e₁ ⊔ graph e₂).Adj (ι (Sum.inr x)) (ι (Sum.inl y)) ↔
            (f₁.graph ⊕g f₂.graph).Adj _ _
          refine ⟨fun h => ?_, fun h => (not_adj_inr_inl _ _ _ _ h).elim⟩
          rcases h with h | h
          · exact (hn2 x _ (adj_mem e₁ h).1 rfl).elim
          · exact (hn1 y _ (adj_mem e₂ h).2 rfl).elim
        · change (graph e₁ ⊔ graph e₂).Adj (ι (Sum.inr x)) (ι (Sum.inr y)) ↔
            (f₁.graph ⊕g f₂.graph).Adj _ _
          rw [sup_adj, sum_adj_inr, ← ha₂ x y]
          exact ⟨fun h => h.resolve_left fun h' => hn2 x _ (adj_mem e₁ h').1 rfl, Or.inr⟩
  | .join a b hab f, ι, hι => by
      obtain ⟨e, nd, op, hv, hl, ha⟩ := lax_of_ours f ι hι
      refine ⟨.addEdges a b e, nd, ?_, hv, hl, fun x y => ?_⟩
      · simp [opsOk, op, hab]
      · exact join_adj_iff (graph e) f.graph (cls e) f.label ι hι hl ha a b x y
  | .relabel a b f, ι, hι => by
      obtain ⟨e, nd, op, hv, hl, ha⟩ := lax_of_ours f ι hι
      exact ⟨.relabel a b e, nd, op, hv,
        fun x t => mem_cls_relabel e a b t (ι x) (f.label x) (hl x), ha⟩

/-- For a graph on `Fin n` with `n ≥ 1`, Lax's witness formulation of "clique-width at most `k`"
agrees with ours. -/
theorem lax_iff {n k : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    (∃ e : Lax271696.CliqueExpr.Expr n k, Lax271696.CliqueExpr.ValidFor e G) ↔
      Lax334601Proofs.CliqueWidth.CWLe k G := by
  constructor
  · rintro ⟨e, he⟩
    exact cwle_of_lax he
  · rintro (hV | ⟨f, ⟨ψ⟩⟩)
    · exact (hV.false ⟨0, hn⟩).elim
    · obtain ⟨e, nd, op, hv, _, ha⟩ := lax_of_ours f ψ ψ.injective
      refine ⟨e, ⟨⟨nd, op⟩, ?_, ?_⟩⟩
      · exact Finset.eq_univ_iff_forall.2 fun v => (hv v).2 ⟨ψ.symm v, ψ.apply_symm_apply v⟩
      · ext u v
        have h := ha (ψ.symm u) (ψ.symm v)
        rw [ψ.apply_symm_apply, ψ.apply_symm_apply] at h
        rw [h]
        exact ψ.symm.map_adj_iff

end Lax334601Proofs.LaxIff
