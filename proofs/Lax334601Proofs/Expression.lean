import Mathlib.Data.Fintype.Card
import Lax271696.CliqueExpr

namespace Lax334601Proofs.Expression
open Lax271696.CliqueExpr
variable {n k : ℕ} {e : Expr n k} {x y : Fin n} {i j : Fin k}

theorem mem_leaf (a : Expr n k) : x ∈ verts a ↔ x ∈ leafIds a := by
  induction a <;> simp_all [verts, leafIds]

theorem class_mem (a : Expr n k) (t : Fin k) (h : x ∈ cls a t) : x ∈ verts a := by
  induction a generalizing t <;> simp [cls, verts] at * <;> (try split_ifs at *) <;> (try simp_all only [Finset.mem_union, Finset.notMem_empty]) <;> grind

theorem has_color (a : Expr n k) (h : x ∈ verts a) : ∃ t, x ∈ cls a t := by
  induction a with
  | leaf v l => exact ⟨l, by simpa [cls,verts] using h⟩
  | union a b ia ib =>
    simp [verts] at h
    rcases h with ha|hb
    · obtain ⟨t,ht⟩ := ia ha
      exact ⟨t, by simp [cls,ht]⟩
    · obtain ⟨t,ht⟩ := ib hb
      exact ⟨t, by simp [cls,ht]⟩
  | addEdges _ _ _ ih => exact ih h
  | relabel s t a ih =>
    obtain ⟨l,hl⟩ := ih h
    exact ⟨if l = s then t else l, by split_ifs <;> simp [cls] <;> (try split_ifs) <;> (try simp only [Finset.mem_union]) <;> grind⟩

theorem support (a : Expr n k) (h : (graph a).Adj x y) : x ∈ verts a ∧ y ∈ verts a := by
  induction a with
  | leaf => simp [graph] at h
  | union a b ia ib => simp [graph] at h; simp [verts]; grind
  | relabel _ _ _ ih => exact ih h
  | addEdges s t a ih =>
    simp [graph, SimpleGraph.fromRel] at h
    simp [verts]
    grind [class_mem]

theorem separate {a b : Expr n k} (h : Valid (.union a b))
    (ha : x ∈ verts a) (hb : x ∈ verts b) : False :=
  (List.nodup_append.mp h.nodup).2.2 x ((mem_leaf a).mp ha) x ((mem_leaf b).mp hb) rfl

theorem unique_color (h : Valid e) (hi : x ∈ cls e i) (hj : x ∈ cls e j) : i = j := by
  induction e generalizing i j with
  | leaf => simp [cls] at *; grind
  | union a b ia ib =>
    have hn := List.nodup_append.mp h.nodup
    have ho := Bool.and_eq_true_iff.mp h.ops
    have ua := @ia i j ⟨hn.1,ho.1⟩
    have ub := @ib i j ⟨hn.2.1,ho.2⟩
    simp [cls] at hi hj
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact ua hi hj
    · exact (separate h (class_mem _ _ hi) (class_mem _ _ hj)).elim
    · exact (separate h (class_mem _ _ hj) (class_mem _ _ hi)).elim
    · exact ub hi hj
  | addEdges _ _ _ ih => exact ih ⟨h.nodup,(Bool.and_eq_true_iff.mp h.ops).2⟩ hi hj
  | relabel s t a ih =>
    have u (p q : Fin k) := @ih p q ⟨h.nodup,h.ops⟩
    simp only [cls] at hi hj
    split_ifs at hi hj <;> (try simp only [Finset.mem_union, Finset.notMem_empty] at *) <;> grind

/-- Constraints inherited from the part of the expression above a node. -/
structure Context (G : SimpleGraph (Fin n)) (a : Expr n k) : Prop where
  valid : Valid a
  persist : ∀ {i x y z}, x ∈ cls a i → y ∈ cls a i → z ∉ verts a →
    G.Adj x z → G.Adj y z
  forced : ∀ {i j x y}, x ∈ cls a i → y ∈ cls a j → G.Adj x y →
    ¬ (graph a).Adj x y → i ≠ j ∧ ∀ {u v}, u ∈ cls a i → v ∈ cls a j → G.Adj u v
  sub : ∀ {x y}, (graph a).Adj x y → G.Adj x y

variable {G : SimpleGraph (Fin n)}

theorem root (h : ValidFor e G) : Context G e where
  valid := h.toValid
  persist := by simp [h.verts_eq]
  forced := by simp [h.graph_eq]; grind
  sub := by simp [h.graph_eq]

theorem Context.left {a b : Expr n k} (h : Context G (.union a b)) : Context G a where
  valid := ⟨(List.nodup_append.mp h.valid.nodup).1,(Bool.and_eq_true_iff.mp h.valid.ops).1⟩
  sub := fun hxy => h.sub (Or.inl hxy)
  forced := by
    intro i j x y hx hy he hn
    have hu := h.forced (i := i) (j := j) (by simp [cls,hx]) (by simp [cls,hy]) he (by
      rintro (ha|hb)
      · exact hn ha
      · exact separate h.valid (class_mem _ _ hx) (support b hb).1)
    exact ⟨hu.1,fun hu' hv' => hu.2 (by simp [cls,hu']) (by simp [cls,hv'])⟩
  persist := by
    intro i x y z hx hy hz he
    have hx' : x ∈ cls (.union a b) i := by simp [cls,hx]
    have hy' : y ∈ cls (.union a b) i := by simp [cls,hy]
    by_cases hb : z ∈ verts b
    · obtain ⟨j,hj⟩ := has_color b hb
      have hz' : z ∈ cls (.union a b) j := by simp [cls,hj]
      apply (h.forced hx' hz' he ?_).2 hy' hz'
      rintro (ha|hc)
      · exact hz (support a ha).2
      · exact separate h.valid (class_mem _ _ hx) (support b hc).1
    · exact h.persist hx' hy' (by simp [verts,hz,hb]) he

theorem Context.flip {a b : Expr n k} (h : Context G (.union a b)) : Context G (.union b a) := by
  have hn := List.nodup_append.mp h.valid.nodup
  have ho := Bool.and_eq_true_iff.mp h.valid.ops
  refine ⟨⟨List.nodup_append.mpr ⟨hn.2.1,hn.1,fun x hx y hy => (hn.2.2 y hy x hx).symm⟩,
    Bool.and_eq_true_iff.mpr ⟨ho.2,ho.1⟩⟩,?_,?_,?_⟩
  · simpa only [cls,verts,Finset.union_comm] using @h.persist
  · simpa only [cls,graph,Finset.union_comm,sup_comm] using @h.forced
  · simpa only [graph,sup_comm] using @h.sub

theorem Context.relabel (h : Context G (.relabel i j e)) : Context G e := by
  let f := fun t => if t = i then j else t
  have lift {t : Fin k} {v} (hv : v ∈ cls e t) : v ∈ cls (.relabel i j e) (f t) := by
    simp only [cls,f]
    split_ifs <;> (try simp only [Finset.mem_union]) <;> grind
  refine ⟨⟨h.valid.nodup,h.valid.ops⟩,fun hx hy hz => h.persist (lift hx) (lift hy) hz,?_,h.sub⟩
  intro s t x y hx hy he hn
  have hu := h.forced (lift hx) (lift hy) he hn
  exact ⟨fun eq => hu.1 (congrArg f eq), fun ha hb => hu.2 (lift ha) (lift hb)⟩

theorem Context.join (h : Context G (.addEdges i j e)) : Context G e := by
  have hv : Valid e := ⟨h.valid.nodup,(Bool.and_eq_true_iff.mp h.valid.ops).2⟩
  have ne : i ≠ j := by simpa using (Bool.and_eq_true_iff.mp h.valid.ops).1
  have complete {u v} (hu : u ∈ cls e i) (hw : v ∈ cls e j) : G.Adj u v := by
    have d : u ≠ v := by
      rintro rfl
      exact ne (unique_color hv hu hw)
    apply h.sub
    simp [graph, SimpleGraph.fromRel, hu, hw, d]
  refine ⟨hv,h.persist,?_,fun ha => h.sub (Or.inl ha)⟩
  intro s t x y hx hy he hn
  by_cases ha : (graph (.addEdges i j e)).Adj x y
  · simp [graph, SimpleGraph.fromRel, hn] at ha
    have eq (r : Fin k) (hxr : x ∈ cls e r) := unique_color hv hx hxr
    have eq' (r : Fin k) (hyr : y ∈ cls e r) := unique_color hv hy hyr
    have cases' : s = i ∧ t = j ∨ s = j ∧ t = i := by grind
    rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨ne, fun hu hw => complete hu hw⟩
    · exact ⟨ne.symm, fun hu hw => (complete hw hu).symm⟩
  · exact h.forced hx hy he ha

inductive Below (a : Expr n k) : Expr n k → Prop
  | self : Below a a
  | left {b c} : Below a b → Below a (.union b c)
  | right {b c} : Below a c → Below a (.union b c)
  | join {b i j} : Below a b → Below a (.addEdges i j b)
  | rename {b i j} : Below a b → Below a (.relabel i j b)

theorem Below.context {a e : Expr n k} (h : Below a e) (hc : Context G e) : Context G a :=
  match h with
  | .self => hc
  | .left sub => sub.context hc.left
  | .right sub => sub.context hc.flip.left
  | .join sub => sub.context hc.join
  | .rename sub => sub.context hc.relabel

theorem outside_bound {m : ℕ} (h : Context G e) (v : Fin m → Fin n)
    (present : ∀ a, v a ∈ verts e)
    (distinct : ∀ a b, a ≠ b → ∃ z, z ∉ verts e ∧
      ¬ (G.Adj (v a) z ↔ G.Adj (v b) z)) : m ≤ k := by
  choose f hf using fun a => has_color e (present a)
  have inj : Function.Injective f := by
    intro a b eq
    by_contra ne
    obtain ⟨z,hz,d⟩ := distinct a b ne
    have ha := hf a
    rw [eq] at ha
    exact d ⟨h.persist ha (hf b) hz,h.persist (hf b) ha hz⟩
  simpa using Fintype.card_le_of_injective f inj

end Lax334601Proofs.Expression
