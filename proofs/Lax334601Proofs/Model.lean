import Lax334601Proofs.Expression
import Lax334601Proofs.CW7.Glue
import Mathlib.Data.Fintype.Sum

/-! Partition trees and clique-width expressions. Every node of an
expression for a graph carries a partition tree for the target graph.
Conversely a partition tree on a nonempty vertex set is realized by an
expression, up to a renaming of the labels. -/

namespace Lax334601Proofs.Model

open Lax271696.CliqueExpr Lax334601Proofs.Expression Lax334601Proofs.CW7

variable {n k : ℕ}

/-- The label of each vertex at the root of an expression. -/
def label : Expr n k → Fin n → Fin k
  | .leaf _ l => fun _ => l
  | .union a b => fun x => if x ∈ verts a then label a x else label b x
  | .addEdges _ _ a => label a
  | .relabel i j a => fun x => if label a x = i then j else label a x

theorem relabel_mem {e : Expr n k} {x : Fin n} {c : Fin k} (i j : Fin k)
    (h : x ∈ cls e c) : x ∈ cls (.relabel i j e) (if c = i then j else c) := by
  simp only [cls]
  split_ifs <;> simp_all

theorem mem_label : ∀ (e : Expr n k) {x : Fin n}, x ∈ verts e → x ∈ cls e (label e x)
  | .leaf v l, x, h => by simp_all [verts, cls, label]
  | .union a b, x, h => by
      simp only [verts, Finset.mem_union] at h
      simp only [cls, label, Finset.mem_union]
      split_ifs with ha
      · exact .inl (mem_label a ha)
      · exact .inr (mem_label b (h.resolve_left ha))
  | .addEdges _ _ a, x, h => mem_label a h
  | .relabel i j a, x, h => relabel_mem i j (mem_label a h)


theorem union_not_adj {a b : Expr n k} (h : Valid (.union a b)) {x y : Fin n}
    (hx : x ∈ verts a) (hy : y ∈ verts b) : ¬ (graph (.union a b)).Adj x y := by
  intro e
  rcases e with e | e
  · exact separate h (support a e).2 hy
  · exact separate h hx (support b e).1

/-- Every node of an expression yields a partition tree for the target graph. -/
theorem tree_of_context {G : SimpleGraph (Fin n)} :
    ∀ {a : Expr n k}, Context G a → Tree G.Adj (· ∈ verts a) (label a)
  | .leaf v l, _ => .leaf _ _ fun x y hx hy => by
      simp only [verts, Finset.mem_singleton] at hx hy
      rw [hx, hy]
  | .union a b, h => by
      have ta := tree_of_context h.left
      have tb := tree_of_context h.flip.left
      refine .fork _ _ (fun x => decide (x ∈ verts a)) ?_ ?_
      · intro x y hx hy e ne
        have hxy : (x ∈ verts a ∧ y ∈ verts b) ∨ (y ∈ verts a ∧ x ∈ verts b) := by
          simp only [verts, Finset.mem_union] at hx hy
          by_cases g : x ∈ verts a <;> by_cases g' : y ∈ verts a <;> simp_all
        have nadj : ¬ (graph (.union a b)).Adj x y := by
          rcases hxy with ⟨p, q⟩ | ⟨p, q⟩
          · exact union_not_adj h.valid p q
          · exact fun g => union_not_adj h.valid p q (g.symm)
        obtain ⟨d, c⟩ := h.forced (mem_label _ hx) (mem_label _ hy) e nadj
        refine ⟨d, fun u v hu hv eu ev => c ?_ ?_⟩
        · rw [← eu]; exact mem_label _ hu
        · rw [← ev]; exact mem_label _ hv
      · rintro (_ | _)
        · refine tb.congr (fun x => ?_) (fun x hx => ?_)
          · simp only [verts, Finset.mem_union, decide_eq_false_iff_not]
            constructor
            · rintro ⟨g | g, g'⟩
              · exact (g' g).elim
              · exact g
            · intro g
              exact ⟨.inr g, fun g' => separate h.valid g' g⟩
          · simp only [decide_eq_false_iff_not] at hx
            simp [label, hx.2]
        · refine ta.congr (fun x => ?_) (fun x hx => ?_)
          · simp only [verts, Finset.mem_union, decide_eq_true_eq]
            exact ⟨fun g => g.2, fun g => ⟨.inl g, g⟩⟩
          · simp only [decide_eq_true_eq] at hx
            simp [label, hx.2]
  | .addEdges _ _ a, h => (tree_of_context (a := a) h.join :)
  | .relabel i j a, h => (tree_of_context h.relabel).map _ fun x y _ _ e => by
      simp only [label, e]

/-! ## Realizing partition trees -/

/-- Renaming all labels of an expression. -/
def rename (σ : Fin k → Fin k) : Expr n k → Expr n k
  | .leaf v l => .leaf v (σ l)
  | .union a b => .union (rename σ a) (rename σ b)
  | .addEdges i j a => .addEdges (σ i) (σ j) (rename σ a)
  | .relabel i j a => .relabel (σ i) (σ j) (rename σ a)

section Rename
variable {σ : Fin k → Fin k}

theorem rename_leafIds : ∀ e : Expr n k, leafIds (rename σ e) = leafIds e
  | .leaf _ _ => rfl
  | .union a b => by simp only [rename, leafIds, rename_leafIds a, rename_leafIds b]
  | .addEdges _ _ a => rename_leafIds a
  | .relabel _ _ a => rename_leafIds a

theorem rename_verts : ∀ e : Expr n k, verts (rename σ e) = verts e
  | .leaf _ _ => rfl
  | .union a b => by simp only [rename, verts, rename_verts a, rename_verts b]
  | .addEdges _ _ a => rename_verts a
  | .relabel _ _ a => rename_verts a

theorem rename_cls (hσ : Function.Injective σ) :
    ∀ (e : Expr n k) (c : Fin k), cls (rename σ e) (σ c) = cls e c
  | .leaf v l, c => by simp [rename, cls, hσ.eq_iff]
  | .union a b, c => by simp only [rename, cls, rename_cls hσ a, rename_cls hσ b]
  | .addEdges _ _ a, c => rename_cls hσ a c
  | .relabel i j a, c => by
      simp only [rename, cls, hσ.eq_iff, rename_cls hσ a]

theorem rename_graph (hσ : Function.Injective σ) :
    ∀ e : Expr n k, graph (rename σ e) = graph e
  | .leaf _ _ => rfl
  | .union a b => by simp only [rename, graph, rename_graph hσ a, rename_graph hσ b]
  | .addEdges i j a => by simp only [rename, graph, rename_graph hσ a, rename_cls hσ a]
  | .relabel _ _ a => rename_graph hσ a

theorem rename_ops (hσ : Function.Injective σ) :
    ∀ e : Expr n k, opsOk (rename σ e) = opsOk e
  | .leaf _ _ => rfl
  | .union a b => by simp only [rename, opsOk, rename_ops hσ a, rename_ops hσ b]
  | .addEdges i j a => by
      simp only [rename, opsOk, rename_ops hσ a]
      by_cases h : i = j
      · subst h; simp
      · rw [show (σ i != σ j) = true from bne_iff_ne.mpr (hσ.ne h),
          show (i != j) = true from bne_iff_ne.mpr h]
  | .relabel _ _ a => rename_ops hσ a

theorem rename_valid (hσ : Function.Injective σ) {e : Expr n k} (h : Valid e) :
    Valid (rename σ e) :=
  ⟨by rw [rename_leafIds]; exact h.nodup, by rw [rename_ops hσ]; exact h.ops⟩

end Rename

/-- Relabeling along a list of labels. -/
def mergeList (ρ : Fin k → Fin k) (L : List (Fin k)) (e : Expr n k) : Expr n k :=
  L.foldl (fun e a => .relabel a (ρ a) e) e

/-- Merging every class `c` into the class `ρ c`. -/
def merge (ρ : Fin k → Fin k) (e : Expr n k) : Expr n k := mergeList ρ (List.finRange k) e

section Merge
variable {ρ : Fin k → Fin k}

theorem mergeList_cls (hρ : ∀ a, ρ (ρ a) = ρ a) :
    ∀ (L : List (Fin k)) (e : Expr n k) {x : Fin n} {c : Fin k}, x ∈ cls e c →
      x ∈ cls (mergeList ρ L e) (if c ∈ L then ρ c else c)
  | [], e, x, c, h => by simpa [mergeList] using h
  | a :: L, e, x, c, h => by
      have h' := relabel_mem a (ρ a) h
      have ih := mergeList_cls hρ L _ h'
      simp only [mergeList, List.foldl_cons] at ih ⊢
      by_cases ca : c = a
      · subst c
        simp only [if_true, List.mem_cons, true_or] at ih ⊢
        split_ifs at ih
        · rwa [hρ] at ih
        · exact ih
      · simp only [ca, if_false, List.mem_cons, false_or] at ih ⊢
        exact ih

theorem mergeList_verts : ∀ (L : List (Fin k)) (e : Expr n k),
    verts (mergeList ρ L e) = verts e ∧ leafIds (mergeList ρ L e) = leafIds e ∧
      graph (mergeList ρ L e) = graph e ∧ opsOk (mergeList ρ L e) = opsOk e
  | [], e => by simp [mergeList]
  | a :: L, e => by
      have := mergeList_verts L (.relabel a (ρ a) e)
      simp only [mergeList, List.foldl_cons] at this ⊢
      exact this

theorem merge_cls (hρ : ∀ a, ρ (ρ a) = ρ a) {e : Expr n k} {x : Fin n} {c : Fin k}
    (h : x ∈ cls e c) : x ∈ cls (merge ρ e) (ρ c) := by
  have := mergeList_cls hρ (List.finRange k) e h
  simpa [merge] using this

theorem merge_valid {e : Expr n k} (h : Valid e) : Valid (merge ρ e) := by
  obtain ⟨_, a, _, b⟩ := mergeList_verts (ρ := ρ) (List.finRange k) e
  exact ⟨by unfold merge; rw [a]; exact h.nodup, by unfold merge; rw [b]; exact h.ops⟩

theorem merge_verts (e : Expr n k) : verts (merge ρ e) = verts e :=
  (mergeList_verts (List.finRange k) e).1

theorem merge_graph (e : Expr n k) : graph (merge ρ e) = graph e :=
  (mergeList_verts (List.finRange k) e).2.2.1

end Merge

/-- Adding the joins of a list of label pairs. -/
def joins : List (Fin k × Fin k) → Expr n k → Expr n k
  | [], e => e
  | p :: ps, e => .addEdges p.1 p.2 (joins ps e)

section Joins

theorem joins_basic : ∀ (ps : List (Fin k × Fin k)) (e : Expr n k),
    verts (joins ps e) = verts e ∧ leafIds (joins ps e) = leafIds e ∧
      cls (joins ps e) = cls e
  | [], e => by simp [joins]
  | p :: ps, e => by
      have := joins_basic ps e
      simp only [joins, verts, leafIds, cls]
      exact this

theorem joins_ops : ∀ (ps : List (Fin k × Fin k)) (e : Expr n k),
    (∀ p ∈ ps, p.1 ≠ p.2) → opsOk e = true → opsOk (joins ps e) = true
  | [], e, _, h => h
  | p :: ps, e, hp, h => by
      simp only [joins, opsOk, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hp p (by simp), joins_ops ps e (fun q hq => hp q (by simp [hq])) h⟩

theorem joins_adj : ∀ (ps : List (Fin k × Fin k)) (e : Expr n k) (x y : Fin n),
    (graph (joins ps e)).Adj x y ↔ (graph e).Adj x y ∨ ∃ p ∈ ps, x ≠ y ∧
      ((x ∈ cls e p.1 ∧ y ∈ cls e p.2) ∨ (y ∈ cls e p.1 ∧ x ∈ cls e p.2))
  | [], e, x, y => by simp [joins]
  | p :: ps, e, x, y => by
      have ih := joins_adj ps e x y
      have hc := (joins_basic ps e).2.2
      simp only [joins, graph, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj, ih, hc,
        List.mem_cons]
      constructor
      · rintro ((g | ⟨q, hq, g⟩) | g)
        · exact .inl g
        · exact .inr ⟨q, .inr hq, g⟩
        · exact .inr ⟨p, .inl rfl, g⟩
      · rintro (g | ⟨q, rfl | hq, g⟩)
        · exact .inl (.inl g)
        · exact .inr g
        · exact .inl (.inr ⟨q, hq, g⟩)

end Joins

/-- An injective partial renaming extends to an injective renaming. -/
theorem extend {s : Set (Fin k)} {f : Fin k → Fin k} (hf : Set.InjOn f s) :
    ∃ π : Fin k → Fin k, Function.Injective π ∧ ∀ a ∈ s, π a = f a := by
  classical
  obtain ⟨g, hg⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (t := Finset.univ)
    (by simp) (fun a _ => Finset.mem_coe.mpr (Finset.mem_univ (f a))) hf
  exact ⟨fun a => (g a : Fin k), fun a b e => g.injective (Subtype.ext e), hg⟩

/-- An expression realizes a partition tree on `P` when it creates exactly
the vertices of `P` with the induced target graph, and its labels are the
labels of the tree up to an injective renaming. -/
structure Realizes (G : SimpleGraph (Fin n)) (P : Fin n → Prop) (l : Fin n → Fin k)
    (e : Expr n k) : Prop where
  valid : Valid e
  verts : ∀ x, x ∈ verts e ↔ P x
  adj : ∀ x y, (graph e).Adj x y ↔ P x ∧ P y ∧ G.Adj x y
  lab : ∃ π : Fin k → Fin k, Function.Injective π ∧ ∀ x, P x → x ∈ cls e (π (l x))

section Realize
variable {G : SimpleGraph (Fin n)}

theorem Realizes.exact {P : Fin n → Prop} {l : Fin n → Fin k} {e : Expr n k}
    (h : Realizes G P l e) : ∃ e', Realizes G P l e' ∧ ∀ x, P x → x ∈ cls e' (l x) := by
  obtain ⟨π, hπ, hl⟩ := h.lab
  have bij : Function.Bijective π := Finite.injective_iff_bijective.mp hπ
  let σ := (Equiv.ofBijective π bij).symm
  have hσ : Function.Injective σ := σ.injective
  refine ⟨rename σ e, ⟨rename_valid hσ h.valid, ?_, ?_, ⟨id, Function.injective_id, ?_⟩⟩, ?_⟩
  · intro x; rw [rename_verts]; exact h.verts x
  · intro x y; rw [rename_graph hσ]; exact h.adj x y
  all_goals
    intro x hx
    have e1 : σ (π (l x)) = l x := (Equiv.ofBijective π bij).symm_apply_apply (l x)
    have := rename_cls hσ e (π (l x))
    rw [e1] at this
    change x ∈ cls (rename σ e) (l x)
    rw [this]
    exact hl x hx

theorem Realizes.cls_iff {P : Fin n → Prop} {l : Fin n → Fin k} {e : Expr n k}
    (h : Realizes G P l e) (hl : ∀ x, P x → x ∈ cls e (l x)) {x : Fin n} {c : Fin k} :
    x ∈ cls e c ↔ P x ∧ l x = c := by
  constructor
  · intro g
    have px := (h.verts x).mp (class_mem e c g)
    exact ⟨px, unique_color h.valid (hl x px) g⟩
  · rintro ⟨px, rfl⟩
    exact hl x px

theorem realize {P : Fin n → Prop} {l : Fin n → Fin k} (t : Tree G.Adj P l) :
    (∃ x, P x) → ∃ e, Realizes G P l e := by
  induction t with
  | leaf P l h =>
    rintro ⟨x₀, h₀⟩
    refine ⟨.leaf x₀ (l x₀), ⟨⟨by simp [leafIds], rfl⟩, ?_, ?_, ⟨id, Function.injective_id, ?_⟩⟩⟩
    · intro x
      simp only [verts, Finset.mem_singleton]
      exact ⟨fun e => e ▸ h₀, fun hx => h hx h₀⟩
    · intro x y
      simp only [graph, SimpleGraph.bot_adj, false_iff, not_and]
      intro hx hy a
      rw [h hx h₀, h hy h₀] at a
      exact G.loopless.irrefl _ a
    · intro x hx
      rw [h hx h₀]
      simp [cls]
  | @map P l t l' r ih =>
    intro ne
    classical
    obtain ⟨e, he⟩ := ih ne
    obtain ⟨π, hπ, hl⟩ := he.lab
    -- a representative current label for each new label
    let R : Fin k → Fin k := fun b =>
      if h : ∃ x, P x ∧ l' x = b then π (l h.choose) else b
    let ρ : Fin k → Fin k := fun c =>
      if h : ∃ x, P x ∧ π (l x) = c then R (l' h.choose) else c
    have key {x y : Fin n} (hx : P x) (hy : P y) (e : π (l x) = π (l y)) : l' x = l' y :=
      r hx hy (hπ e)
    have R_spec {x : Fin n} (hx : P x) : ∃ y, P y ∧ l' y = l' x ∧ R (l' x) = π (l y) := by
      have h : ∃ y, P y ∧ l' y = l' x := ⟨x, hx, rfl⟩
      refine ⟨h.choose, h.choose_spec.1, h.choose_spec.2, ?_⟩
      simp only [R, dif_pos h]
    have ρ_used {x : Fin n} (hx : P x) : ρ (π (l x)) = R (l' x) := by
      have h : ∃ y, P y ∧ π (l y) = π (l x) := ⟨x, hx, rfl⟩
      simp only [ρ, dif_pos h]
      rw [key h.choose_spec.1 hx h.choose_spec.2]
    have hρ : ∀ c, ρ (ρ c) = ρ c := by
      intro c
      by_cases h : ∃ x, P x ∧ π (l x) = c
      · obtain ⟨x, hx, rfl⟩ := h
        rw [ρ_used hx]
        obtain ⟨y, hy, ey, ry⟩ := R_spec hx
        rw [ry, ρ_used hy, ey]
        exact ry
      · simp only [ρ, dif_neg h]
    have inj : Set.InjOn R {b | ∃ x, P x ∧ l' x = b} := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ eq
      obtain ⟨x', hx', ex, rx⟩ := R_spec hx
      obtain ⟨y', hy', ey, ry⟩ := R_spec hy
      rw [rx, ry] at eq
      rw [← ex, ← ey]
      exact key hx' hy' eq
    obtain ⟨π', hπ', ext⟩ := extend inj
    refine ⟨merge ρ e, ⟨merge_valid he.valid, ?_, ?_, ⟨π', hπ', ?_⟩⟩⟩
    · intro x; rw [merge_verts]; exact he.verts x
    · intro x y; rw [merge_graph]; exact he.adj x y
    · intro x hx
      rw [ext _ ⟨x, hx, rfl⟩, ← ρ_used hx]
      exact merge_cls hρ (hl x hx)
  | fork P l s h t ih =>
    classical
    intro ne
    by_cases n0 : ∃ x, P x ∧ s x = false
    · by_cases n1 : ∃ x, P x ∧ s x = true
      · obtain ⟨e0, h0⟩ := ih false n0
        obtain ⟨e1, h1⟩ := ih true n1
        obtain ⟨f0, g0, l0⟩ := h0.exact
        obtain ⟨f1, g1, l1⟩ := h1.exact
        let u : Expr n k := .union f0 f1
        have mem0 (x) : x ∈ verts f0 ↔ P x ∧ s x = false := g0.verts x
        have mem1 (x) : x ∈ verts f1 ↔ P x ∧ s x = true := g1.verts x
        have hu : Valid u := by
          refine ⟨?_, ?_⟩
          · simp only [u, leafIds]
            refine List.nodup_append.mpr ⟨g0.valid.nodup, g1.valid.nodup, ?_⟩
            intro x hx y hy exy
            subst exy
            have a := (mem0 x).mp ((mem_leaf f0).mpr hx)
            have b := (mem1 x).mp ((mem_leaf f1).mpr hy)
            rw [a.2] at b
            exact Bool.false_ne_true b.2
          · simp only [u, opsOk, Bool.and_eq_true]
            exact ⟨g0.valid.ops, g1.valid.ops⟩
        have hcls (x : Fin n) (c : Fin k) : x ∈ cls u c ↔ P x ∧ l x = c := by
          simp only [u, cls, Finset.mem_union, g0.cls_iff l0, g1.cls_iff l1]
          constructor
          · rintro (⟨⟨a, _⟩, b⟩ | ⟨⟨a, _⟩, b⟩) <;> exact ⟨a, b⟩
          · rintro ⟨a, b⟩
            rcases Bool.eq_false_or_eq_true (s x) with hs | hs
            · exact .inr ⟨⟨a, hs⟩, b⟩
            · exact .inl ⟨⟨a, hs⟩, b⟩
        let good : Fin k × Fin k → Prop := fun p => p.1 ≠ p.2 ∧ ∃ x y, P x ∧ P y ∧
          s x ≠ s y ∧ G.Adj x y ∧ l x = p.1 ∧ l y = p.2
        let ps := (List.finRange k ×ˢ List.finRange k).filter fun p => decide (good p)
        have mem_ps (p) : p ∈ ps ↔ good p := by
          obtain ⟨a, b⟩ := p
          simp [ps, List.mem_product]
        refine ⟨joins ps u, ⟨⟨?_, ?_⟩, ?_, ?_, ⟨id, Function.injective_id, ?_⟩⟩⟩
        · rw [(joins_basic ps u).2.1]; exact hu.nodup
        · exact joins_ops ps u (fun p hp => ((mem_ps p).mp hp).1) hu.ops
        · intro x
          rw [(joins_basic ps u).1]
          simp only [u, verts, Finset.mem_union, mem0, mem1]
          constructor
          · rintro (⟨a, _⟩ | ⟨a, _⟩) <;> exact a
          · intro a
            rcases Bool.eq_false_or_eq_true (s x) with hs | hs
            · exact .inr ⟨a, hs⟩
            · exact .inl ⟨a, hs⟩
        · intro x y
          rw [joins_adj]
          simp only [hcls, mem_ps]
          constructor
          · rintro (g | ⟨p, ⟨_, x', y', hx', hy', ne', e', ex', ey'⟩, _, g⟩)
            · rcases g with g | g
              · obtain ⟨⟨a, _⟩, ⟨b, _⟩, c⟩ := (g0.adj x y).mp g
                exact ⟨a, b, c⟩
              · obtain ⟨⟨a, _⟩, ⟨b, _⟩, c⟩ := (g1.adj x y).mp g
                exact ⟨a, b, c⟩
            · have k := (h hx' hy' e' ne').2
              rcases g with ⟨⟨px, lx⟩, ⟨py, ly⟩⟩ | ⟨⟨py, ly⟩, ⟨px, lx⟩⟩
              · exact ⟨px, py, k px py (lx.trans ex'.symm) (ly.trans ey'.symm)⟩
              · exact ⟨px, py, (k py px (ly.trans ex'.symm) (lx.trans ey'.symm)).symm⟩
          · rintro ⟨px, py, a⟩
            by_cases ss : s x = s y
            · left
              rcases Bool.eq_false_or_eq_true (s x) with hs | hs
              · exact .inr ((g1.adj x y).mpr ⟨⟨px, hs⟩, ⟨py, ss ▸ hs⟩, a⟩)
              · exact .inl ((g0.adj x y).mpr ⟨⟨px, hs⟩, ⟨py, ss ▸ hs⟩, a⟩)
            · right
              refine ⟨(l x, l y), ⟨(h px py a ss).1, x, y, px, py, ss, a, rfl, rfl⟩,
                G.ne_of_adj a, .inl ⟨⟨px, rfl⟩, ⟨py, rfl⟩⟩⟩
        · intro x hx
          rw [(joins_basic ps u).2.2]
          exact (hcls x (l x)).mpr ⟨hx, rfl⟩
      · push Not at n1
        obtain ⟨e, he⟩ := ih false n0
        have all (x) (hx : P x) : s x = false := by
          cases g : s x
          · rfl
          · exact (n1 x hx g).elim
        refine ⟨e, ⟨he.valid, fun x => (he.verts x).trans ⟨And.left, fun hx => ⟨hx, all x hx⟩⟩,
          fun x y => (he.adj x y).trans ?_, ?_⟩⟩
        · exact ⟨fun ⟨⟨a, _⟩, ⟨b, _⟩, c⟩ => ⟨a, b, c⟩,
            fun ⟨a, b, c⟩ => ⟨⟨a, all x a⟩, ⟨b, all y b⟩, c⟩⟩
        · obtain ⟨π, hπ, hl⟩ := he.lab
          exact ⟨π, hπ, fun x hx => hl x ⟨hx, all x hx⟩⟩
    · push Not at n0
      obtain ⟨x₀, h₀⟩ := ne
      have all (x) (hx : P x) : s x = true := by
        cases g : s x
        · exact (n0 x hx g).elim
        · rfl
      obtain ⟨e, he⟩ := ih true ⟨x₀, h₀, all x₀ h₀⟩
      refine ⟨e, ⟨he.valid, fun x => (he.verts x).trans ⟨And.left, fun hx => ⟨hx, all x hx⟩⟩,
        fun x y => (he.adj x y).trans ?_, ?_⟩⟩
      · exact ⟨fun ⟨⟨a, _⟩, ⟨b, _⟩, c⟩ => ⟨a, b, c⟩,
          fun ⟨a, b, c⟩ => ⟨⟨a, all x a⟩, ⟨b, all y b⟩, c⟩⟩
      · obtain ⟨π, hπ, hl⟩ := he.lab
        exact ⟨π, hπ, fun x hx => hl x ⟨hx, all x hx⟩⟩

/-- A partition tree on all vertices gives an expression for the graph. -/
theorem validFor_of_tree {l : Fin n → Fin k} (t : Tree G.Adj (fun _ => True) l) (hn : 0 < n) :
    ∃ e : Expr n k, ValidFor e G := by
  obtain ⟨e, he⟩ := realize t ⟨⟨0, hn⟩, trivial⟩
  refine ⟨e, ⟨he.valid, ?_, ?_⟩⟩
  · ext x; simp [he.verts x]
  · ext x y; simp [he.adj x y]

/-- Every node of an expression for `G` carries a partition tree for `G`. -/
theorem tree_of_below {e a : Expr n k} (h : ValidFor e G) (b : Below a e) :
    Tree G.Adj (· ∈ verts a) (label a) :=
  tree_of_context (b.context (root h))

end Realize
end Lax334601Proofs.Model
