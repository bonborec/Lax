import Lax334601Proofs.CW7.Tools

/-! Building partition trees: changing the domain and labels, gluing two
disjoint operands, and operands with few vertices. -/

namespace Lax334601Proofs.CW7
set_option autoImplicit false

variable {V L : Type} {E : Rel V} {P Q : V → Prop} {l l' : V → L}

theorem Tree.congr (t : Tree E P l) (hP : ∀ x, Q x ↔ P x) (hl : ∀ x, Q x → l x = l' x) :
    Tree E Q l' :=
  (t.sub fun x hx => (hP x).mp hx).map l' fun x y hx hy e => by
    rw [← hl x hx, ← hl y hy]; exact e

/-- A union of two disjoint operands. Each edge between them needs two distinct
labels whose classes are complete to one another. -/
theorem Tree.glue (sym : ∀ x y, E x y → E y x) (t : Tree E P l) (u : Tree E Q l)
    (disj : ∀ x, P x → Q x → False)
    (cross : ∀ x y, P x → Q y → E x y → l x ≠ l y ∧
      ∀ a b, (P a ∨ Q a) → (P b ∨ Q b) → l a = l x → l b = l y → E a b) :
    Tree E (fun x => P x ∨ Q x) l := by
  classical
  refine .fork _ l (fun x => decide (Q x)) ?_ ?_
  · intro x y hx hy e ne
    by_cases qx : Q x
    · have qy : ¬ Q y := fun qy => ne (by simp [qx, qy])
      have py : P y := hy.resolve_right qy
      obtain ⟨d, c⟩ := cross y x py qx (sym _ _ e)
      exact ⟨fun h => d h.symm, fun a b ha hb ea eb => sym _ _ (c b a hb ha eb ea)⟩
    · have px : P x := hx.resolve_right qx
      have qy : Q y := by
        by_contra qy
        exact ne (by simp [qx, qy])
      exact cross x y px qy e
  · rintro (_ | _)
    · refine t.congr (fun x => ?_) (fun _ _ => rfl)
      simp only [decide_eq_false_iff_not]
      exact ⟨fun ⟨h, q⟩ => h.resolve_right q, fun h => ⟨.inl h, disj x h⟩⟩
    · refine u.congr (fun x => ?_) (fun _ _ => rfl)
      simp only [decide_eq_true_eq]
      exact ⟨fun ⟨_, q⟩ => q, fun h => ⟨.inr h, h⟩⟩

/-- An operand on which some labeling is injective can end with any labels. -/
theorem Tree.small [Fintype L] {f : V → L} (h : ∀ x y, P x → P y → f x = f y → x = y)
    (l : V → L) : Tree E P l :=
  ((distinct (E := E) (c := f) h).recolor (fun _ _ _ _ e => e)).map l
    fun x y hx hy e => by rw [h x y hx hy e]

theorem Tree.single (v : V) (l : V → L) : Tree E (fun x => x = v) l :=
  .leaf _ _ fun _ _ hx hy => hx.trans hy.symm

/-- Adding a single vertex on a fresh label. Every class containing one of its
neighbors must be complete to it. -/
theorem Tree.add (sym : ∀ x y, E x y → E y x) (t : Tree E P l) (v : V) (hv : ¬ P v)
    (fresh : ∀ x, P x → l x ≠ l v)
    (nbr : ∀ x, P x → E x v → ∀ u, P u → l u = l x → E u v) :
    Tree E (fun x => P x ∨ x = v) l := by
  refine Tree.glue sym t (Tree.single v l) (fun x h e => hv (e ▸ h)) ?_
  rintro x y hx rfl e
  refine ⟨fresh x hx, fun a b ha hb ea eb => ?_⟩
  have hb' : b = y := by
    rcases hb with hb | hb
    · exact absurd eb (fresh b hb)
    · exact hb
  subst hb'
  rcases ha with ha | rfl
  · exact nbr x hx e a ha ea
  · exact absurd ea.symm (fresh x hx)

/-- Gluing when crossing edges join label classes that are complete. -/
theorem Tree.glue_rel (sym : ∀ x y, E x y → E y x) (t : Tree E P l) (u : Tree E Q l)
    (disj : ∀ x, P x → Q x → False) (R : L → L → Prop) (ne : ∀ c d, R c d → c ≠ d)
    (cross : ∀ x y, P x → Q y → E x y → R (l x) (l y))
    (complete : ∀ a b, (P a ∨ Q a) → (P b ∨ Q b) → R (l a) (l b) → E a b) :
    Tree E (fun x => P x ∨ Q x) l :=
  Tree.glue sym t u disj fun x y hx hy e =>
    ⟨ne _ _ (cross x y hx hy e), fun a b ha hb ea eb =>
      complete a b ha hb (by rw [ea, eb]; exact cross x y hx hy e)⟩

/-- Adding a vertex without neighbors on any label. -/
theorem Tree.add_iso (sym : ∀ x y, E x y → E y x) (t : Tree E P l) (v : V) (hv : ¬ P v)
    (iso : ∀ x, P x → ¬ E x v) : Tree E (fun x => P x ∨ x = v) l :=
  Tree.glue sym t (Tree.single v l) (fun x h e => hv (e ▸ h))
    (by rintro x y hx rfl e; exact (iso x hx e).elim)

/-- Symmetric edges. -/
def Board.Symm (A : Board) : Prop := ∀ x y, A.edge x y → A.edge y x
def Jobs.Symm (J : Jobs) : Prop := ∀ v w, J.edge v w → J.edge w v

theorem Vertex.adj_symm {A : Board} {J : Jobs} (hA : A.Symm) (hJ : J.Symm) :
    ∀ x y : Vertex A J, Vertex.adj x y → Vertex.adj y x
  | .body x, .body y, h => hA x y h
  | .body _, .wall _, h => h
  | .wall _, .body _, h => h
  | .wall _, .wall _, h => fun e => h e.symm
  | .wall _, .job _, h => h
  | .job _, .wall _, h => h
  | .job v, .job w, h => hJ v w h
  | .body _, .job _, h => h
  | .job _, .body _, h => h

theorem Branch.board_symm {a : Bool → Board} (h : ∀ i, (a i).Symm) : (Branch.board a).Symm := by
  rintro (⟨i, x⟩ | _ | _ | _ | _) (⟨j, y⟩ | _ | _ | _ | _) e
  · obtain ⟨rfl, e⟩ := e
    exact ⟨rfl, h _ _ _ e⟩
  all_goals simp_all [Branch.board, Branch.edge]
  exact Ne.symm e

theorem Leaf.board_symm : Leaf.board.Symm := by
  rintro (⟨_, _⟩ | _) (⟨_, _⟩ | _) e <;> simp_all [Leaf.board, Leaf.edge]
  exact Ne.symm e.2

theorem Shape.board_symm : ∀ t : Shape, t.board.Symm
  | .leaf => Leaf.board_symm
  | .fork l r => Branch.board_symm fun i => by
      cases i
      · exact Shape.board_symm l
      · exact Shape.board_symm r

end Lax334601Proofs.CW7
