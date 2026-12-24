import Lax334601Proofs.Model

/-!
Certificates for partition trees. A certificate is read through an accessor `c : ℕ → ℕ` of a
list of numbers. The first entry is the number of nodes. Node `t` occupies `3 + 3n` entries from
`1 + t (3 + 3n)`: a fork flag, two children, a membership flag for each vertex, an inner label
for each vertex and an outer label for each vertex. A fork splits its vertices between its
children with the crossing condition on its inner labels; the outer labels coarsen the inner
ones. Valid certificates give partition trees, and every partition tree gives a valid
certificate with fewer than twice as many nodes as vertices.
-/

namespace Lax334601Proofs.Member

set_option autoImplicit false

open Lax334601Proofs.CW7 Lax271696.CliqueExpr

section
variable (n : ℕ) (c : ℕ → ℕ)

def base (t : ℕ) : ℕ := 1 + t * (3 + 3 * n)
def isFork (t : ℕ) : Prop := c (base n t) ≠ 0
def ch0 (t : ℕ) : ℕ := c (base n t + 1)
def ch1 (t : ℕ) : ℕ := c (base n t + 2)
def mem (t v : ℕ) : Prop := c (base n t + 3 + v) ≠ 0
def lab (t v : ℕ) : ℕ := c (base n t + 3 + n + v)
def out (t v : ℕ) : ℕ := c (base n t + 3 + 2 * n + v)

variable (k : ℕ) (E : ℕ → ℕ → Prop)

/-- Equal labels `f` on the vertices of node `s` give equal labels `g`. -/
def RefOk (s : ℕ) (f g : ℕ → ℕ) : Prop :=
  ∀ u < n, ∀ v < n, mem n c s u → mem n c s v → f u = f v → g u = g v

/-- A leaf contains at most one vertex. -/
def LeafOk (t : ℕ) : Prop := ∀ u < n, ∀ v < n, mem n c t u → mem n c t v → u = v

/-- Crossing edges of a fork are complete joins of distinct inner label classes. -/
def CrossOk (t : ℕ) : Prop :=
  ∀ x < n, ∀ y < n, mem n c t x → mem n c t y → E x y →
    (mem n c (ch1 n c t) x ↔ ¬ mem n c (ch1 n c t) y) →
    lab n c t x ≠ lab n c t y ∧
      ∀ u < n, ∀ v < n, mem n c t u → mem n c t v → lab n c t u = lab n c t x →
        lab n c t v = lab n c t y → E u v

/-- A fork is split into its two later children, whose outer labels refine its inner labels. -/
def ForkOk (t : ℕ) : Prop :=
  (t < ch0 n c t ∧ ch0 n c t < c 0 ∧ t < ch1 n c t ∧ ch1 n c t < c 0) ∧
  (∀ v < n, (mem n c t v ↔ mem n c (ch0 n c t) v ∨ mem n c (ch1 n c t) v) ∧
    ¬ (mem n c (ch0 n c t) v ∧ mem n c (ch1 n c t) v)) ∧
  RefOk n c (ch0 n c t) (out n c (ch0 n c t)) (lab n c t) ∧
  RefOk n c (ch1 n c t) (out n c (ch1 n c t)) (lab n c t) ∧ CrossOk n c E t

def NodeOk (t : ℕ) : Prop :=
  (∀ v < n, mem n c t v → lab n c t v < k ∧ out n c t v < k) ∧
  RefOk n c t (lab n c t) (out n c t) ∧
  (¬ isFork n c t → LeafOk n c t) ∧ (isFork n c t → ForkOk n c E t)

/-- A valid certificate: a root containing every vertex, and valid nodes. -/
def CertOk : Prop := 0 < c 0 ∧ (∀ v < n, mem n c 0 v) ∧ ∀ t < c 0, NodeOk n c k E t

end

/-! ## Soundness -/

section Sound
variable {n k : ℕ} {c : ℕ → ℕ} {E : ℕ → ℕ → Prop} {G : SimpleGraph (Fin n)}

/-- Numbers as labels. -/
def toF (hk : 0 < k) (f : ℕ → ℕ) (v : Fin n) : Fin k :=
  if h : f v < k then ⟨_, h⟩ else ⟨0, hk⟩

theorem toF_eq (hk : 0 < k) {f : ℕ → ℕ} {u v : Fin n} (hu : f u < k) (hv : f v < k) :
    toF hk f u = toF hk f v ↔ f u = f v := by
  simp only [toF, dif_pos hu, dif_pos hv, Fin.mk.injEq]

theorem refines_of (hk : 0 < k) {s : ℕ} {f g : ℕ → ℕ} (r : RefOk n c s f g)
    (hf : ∀ v : Fin n, mem n c s v → f v < k) (hg : ∀ v : Fin n, mem n c s v → g v < k) :
    Refines (fun v : Fin n => mem n c s v) (toF hk f) (toF hk g) := by
  intro u v mu mv e
  rw [toF_eq hk (hf u mu) (hf v mv)] at e
  rw [toF_eq hk (hg u mu) (hg v mv)]
  exact r u u.isLt v v.isLt mu mv e

theorem tree_of_node (hk : 0 < k) (hE : ∀ u v : Fin n, G.Adj u v ↔ E u v)
    (h : ∀ t < c 0, NodeOk n c k E t) :
    ∀ d, ∀ t < c 0, c 0 - t = d →
      Tree G.Adj (fun v : Fin n => mem n c t v) (toF hk (out n c t)) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro t ht hd
  obtain ⟨hl, inner, leaf, fork⟩ := h t ht
  have lt (s : ℕ) (hs : s < c 0) (v : Fin n) (m : mem n c s v) :=
    (h s hs).1 v v.isLt m
  refine Tree.map ?_ _ (refines_of hk inner (fun v m => (lt t ht v m).1)
    (fun v m => (lt t ht v m).2))
  by_cases hf : isFork n c t
  · obtain ⟨⟨a1, a2, b1, b2⟩, part, ra, rb, cross⟩ := fork hf
    have ta := ih _ (by omega) _ a2 rfl
    have tb := ih _ (by omega) _ b2 rfl
    have sa (v : Fin n) (m : mem n c (ch0 n c t) v) : mem n c t v :=
      ((part v v.isLt).1).mpr (Or.inl m)
    have sb (v : Fin n) (m : mem n c (ch1 n c t) v) : mem n c t v :=
      ((part v v.isLt).1).mpr (Or.inr m)
    refine .fork _ _ (fun v => decide (mem n c (ch1 n c t) v)) ?_ ?_
    · intro x y mx my e ne
      have ne' : mem n c (ch1 n c t) x ↔ ¬ mem n c (ch1 n c t) y := by
        by_cases hx : mem n c (ch1 n c t) x <;> by_cases hy : mem n c (ch1 n c t) y <;>
          simp_all
      obtain ⟨d1, d2⟩ := cross x x.isLt y y.isLt mx my ((hE x y).mp e) ne'
      refine ⟨fun q => d1 ((toF_eq hk (lt t ht x mx).1 (lt t ht y my).1).mp q), ?_⟩
      intro u v mu mv eu ev
      rw [toF_eq hk (lt t ht u mu).1 (lt t ht x mx).1] at eu
      rw [toF_eq hk (lt t ht v mv).1 (lt t ht y my).1] at ev
      exact (hE u v).mpr (d2 u u.isLt v v.isLt mu mv eu ev)
    · intro i
      cases i
      · refine (ta.map _ (refines_of hk ra (fun v m => (lt _ a2 v m).2)
          (fun v m => (lt t ht v (sa v m)).1))).congr ?_ fun _ _ => rfl
        intro v
        have := part v v.isLt
        simp only [decide_eq_false_iff_not]
        constructor
        · rintro ⟨m, nb⟩; exact (this.1.mp m).resolve_right nb
        · intro m; exact ⟨sa v m, fun mb => this.2 ⟨m, mb⟩⟩
      · refine (tb.map _ (refines_of hk rb (fun v m => (lt _ b2 v m).2)
          (fun v m => (lt t ht v (sb v m)).1))).congr ?_ fun _ _ => rfl
        intro v
        simp only [decide_eq_true_eq]
        exact ⟨fun h => h.2, fun m => ⟨sb v m, m⟩⟩
  · exact .leaf _ _ fun u v mu mv => Fin.ext (leaf hf u u.isLt v v.isLt mu mv)

/-- A valid certificate gives a partition tree on all vertices. -/
theorem tree_of_cert (hE : ∀ u v : Fin n, G.Adj u v ↔ E u v) (h : CertOk n c k E)
    (hn : 0 < n) : ∃ l : Fin n → Fin k, Tree G.Adj (fun _ => True) l := by
  have hk : 0 < k := Nat.zero_lt_of_lt ((h.2.2 0 h.1).1 0 hn (h.2.1 0 hn)).1
  exact ⟨_, (tree_of_node hk hE h.2.2 _ 0 h.1 rfl).congr (fun v => iff_of_true trivial
    (h.2.1 v v.isLt)) fun _ _ => rfl⟩

end Sound

end Lax334601Proofs.Member
