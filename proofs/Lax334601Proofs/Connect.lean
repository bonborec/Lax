import Lax334601Proofs.Flat.Instance
import Lax334601Proofs.Lift.LaxIff
import Lax334601Proofs.Model

/-!
The graph on the positions of the lifted list of flat names. Its clique-width is at most
`7 + d` exactly when the instance is positive.
-/

namespace Lax334601Proofs.Connect

set_option autoImplicit false

open CW7 CW7.Ordinary CW7.Flat CliqueWidth Lax271696.CliqueExpr Lax833301.ThreePartition

/-- Partition trees can be moved along isomorphisms. -/
theorem tree_iso {U W : Type} {G : SimpleGraph U} {H : SimpleGraph W} (φ : G ≃g H)
    {l : W → Label} (t : Tree H.Adj (fun _ => True) l) :
    Tree G.Adj (fun _ => True) (l ∘ φ) :=
  t.pull φ.injective (fun _ _ => trivial) (fun _ _ _ _ => φ.map_adj_iff.symm)

/-- On a nonempty vertex set, seven-label expressions and partition trees agree. -/
theorem valid_iff_tree {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    (∃ e : Expr n 7, ValidFor e G) ↔ ∃ l : Fin n → Label, Tree G.Adj (fun _ => True) l := by
  constructor
  · rintro ⟨e, h⟩
    have t := Model.tree_of_below h .self
    rw [h.verts_eq] at t
    exact ⟨_, by simpa using t⟩
  · rintro ⟨l, t⟩
    exact Model.validFor_of_tree t hn

variable (Q : Instance)

theorem baseQ_pos : 0 < (baseQ Q).length := by
  apply List.length_pos_of_mem (a := ((0 : ℕ), FLoc.y))
  simp only [baseQ, baseList, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨0, by norm_num, .y, by simp [locList, fixedLocs], rfl, rfl⟩

/-- The numbered ordinary graph. -/
abbrev G0 : SimpleGraph (Fin (baseQ Q).length) := listGraph (baseQ Q) badj badj_symm badj_irrefl

theorem cw7_iff : CWLe 7 (qGraph Q) ↔ Q.Positive := by
  let φ : G0 Q ≃g qGraph Q := (enum Q).iso badj_symm badj_irrefl
  rw [← ordinary_iff]
  constructor
  · intro h
    have h0 : CWLe 7 (G0 Q) := h.of_iso φ.symm
    obtain ⟨l, t⟩ :=
      (valid_iff_tree _ (baseQ_pos Q)).mp ((LaxIff.lax_iff (baseQ_pos Q) _).mpr h0)
    exact ⟨_, tree_iso φ.symm t⟩
  · rintro ⟨l, t⟩
    have h0 := (LaxIff.lax_iff (baseQ_pos Q) _).mp
      ((valid_iff_tree _ (baseQ_pos Q)).mpr ⟨_, tree_iso φ t⟩)
    exact h0.of_iso φ

/-- The names of the `d`-fold lift. -/
abbrev names (d : ℕ) : List (LV d Base) := liftNames d (baseQ Q)

/-- The adjacency of the `d`-fold lift. -/
abbrev rels (d : ℕ) : LV d Base → LV d Base → Prop := liftRels d badj

theorem rels_symm (d : ℕ) : ∀ x y, rels d x y → rels d y x := liftRels_symm badj_symm d
theorem rels_irrefl (d : ℕ) : ∀ x, ¬ rels d x x := liftRels_irrefl badj_irrefl d

/-- The numbered graph of the `d`-fold lift. -/
abbrev graph (d : ℕ) : SimpleGraph (Fin (names Q d).length) :=
  listGraph (names Q d) (rels d) (rels_symm d) (rels_irrefl d)

theorem names_pos : ∀ d, 0 < (names Q d).length
  | 0 => baseQ_pos Q
  | _ + 1 => List.length_pos_of_mem List.mem_cons_self

theorem lifted_iff (d : ℕ) :
    (∃ e : Expr (names Q d).length (7 + d), ValidFor e (graph Q d)) ↔ Q.Positive := by
  rw [LaxIff.lax_iff (names_pos Q d), ← cw7_iff, ← cwle_liftG (K := 7) (by norm_num) (qGraph Q) d]
  let φ : graph Q d ≃g liftG d (qGraph Q) := ((enum Q).iter d).iso (rels_symm d) (rels_irrefl d)
  exact ⟨fun h => h.of_iso φ, fun h => h.of_iso φ.symm⟩

end Lax334601Proofs.Connect
