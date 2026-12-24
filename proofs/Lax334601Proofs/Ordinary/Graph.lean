import Lax334601Proofs.CW7.Pack
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! The ordinary graph: copies of a prescribed graph in numbered blocks, with
probes, clocks, fronts and five-cycles. Adjacency between blocks depends only on
the role of the earlier vertex and the set read by the later one, except that
the fronts of a block miss the clock of the next block. -/

namespace Lax334601Proofs.CW7.Ordinary
set_option autoImplicit false
open Vertex

inductive Role where
  | one | two | three | four
  deriving DecidableEq

instance : Fintype Role := ⟨{.one, .two, .three, .four}, by intro x; cases x <;> simp⟩

/-- Roles of the six prescribed outputs `R, B, D, E, W, C`. -/
def roleOf (c : Color) : Role :=
  match c.val with
  | 0 => .one | 1 => .two | 2 => .one | 3 => .two | 4 => .four | _ => .three

/-- Sets read by the six prescribed outputs. -/
def readsOf (c : Color) (r : Role) : Bool :=
  match c.val, r with
  | 0, .four | 1, .four | 4, .one | 4, .two => true
  | _, _ => false

/-- The vertices of one block. -/
inductive Loc (A : Board) (J : Jobs) where
  | hv (x : Vertex A J)
  | y | z1 | z2 | f1 | f2 | h | g | u1 | u2 | u4
  | probe (p : Fin 7)

/-- The probe `p` reads the roles given by the bits of `p + 1`. -/
def probeReads (p : Fin 7) : Role → Bool
  | .one => Nat.testBit (p.val + 1) 0
  | .two => Nat.testBit (p.val + 1) 1
  | .four => Nat.testBit (p.val + 1) 2
  | .three => false

namespace Loc
variable {A : Board} {J : Jobs}

def role : Loc A J → Role
  | hv x => roleOf (output x)
  | y | z1 | z2 | f1 | f2 | u1 => .one
  | g | u2 => .two
  | h | probe _ => .three
  | u4 => .four

def reads : Loc A J → Role → Bool
  | hv x, r => readsOf (output x) r
  | z1, .four | z2, .four | f1, .four | f2, .four | g, .four => true
  | probe p, r => probeReads p r
  | _, _ => false

def front : Loc A J → Bool
  | f1 | f2 | g => true
  | _ => false

def clock : Loc A J → Bool
  | hv (.wall _) => true
  | _ => false

/-- Vertices joined to the clock of their own block. -/
def ticks : Loc A J → Bool
  | y | f1 | f2 | h | g => true
  | _ => false

def cyc : Loc A J → Loc A J → Bool
  | y, z1 | z1, y | z1, f1 | f1, z1 | f1, z2 | z2, f1 | z2, f2 | f2, z2 | f2, y | y, f2 => true
  | h, g | g, h => true
  | u4, f1 | f1, u4 | u4, f2 | f2, u4 | u4, g | g, u4 => true
  | _, _ => false

/-- Edges inside a block. -/
def inside : Loc A J → Loc A J → Prop
  | hv x, hv x' => Vertex.adj x x'
  | hv (.wall _), v => ticks v = true
  | v, hv (.wall _) => ticks v = true
  | hv _, _ | _, hv _ => False
  | v, w => cyc v w = true

end Loc

abbrev V (B : ℕ) (A : Board) (J : Jobs) := Fin B × Loc A J

variable {B : ℕ} {A : Board} {J : Jobs}

/-- An edge from an earlier block `i` to a later block `j`. -/
def later (i : Fin B) (v : Loc A J) (j : Fin B) (w : Loc A J) : Prop :=
  w.reads v.role = true ∧ ¬ (j.val = i.val + 1 ∧ v.front = true ∧ w.clock = true)

def adj : V B A J → V B A J → Prop
  | (i, v), (j, w) =>
    if i = j then Loc.inside v w else if i < j then later i v j w else later j w i v


/-! ## Symmetry and irreflexivity -/

end Lax334601Proofs.CW7.Ordinary

namespace Lax334601Proofs.CW7

def Board.Irrefl (A : Board) : Prop := ∀ x, ¬ A.edge x x
def Jobs.Irrefl (J : Jobs) : Prop := ∀ v, ¬ J.edge v v

theorem Leaf.board_irrefl : Leaf.board.Irrefl := by
  rintro (⟨_, _⟩ | _) e <;> simp_all [Leaf.board, Leaf.edge]

theorem Branch.board_irrefl {a : Bool → Board} (h : ∀ i, (a i).Irrefl) :
    (Branch.board a).Irrefl := by
  rintro (⟨i, x⟩ | _ | _ | _ | _) e
  · exact h i x ((Branch.edge_self i x x).mp e)
  all_goals simp_all [Branch.board, Branch.edge]

theorem Shape.board_irrefl : ∀ t : Shape, t.board.Irrefl
  | .leaf => Leaf.board_irrefl
  | .fork l r => Branch.board_irrefl fun i => by
      cases i
      · exact Shape.board_irrefl l
      · exact Shape.board_irrefl r

theorem Item.tasks_irrefl {I : Type} {n : I → ℕ} (pos : ∀ i, 0 < n i) :
    (Item.tasks n pos).J.Irrefl := by
  rintro (⟨i, p, c⟩ | i) e
  · obtain ⟨_, _, t⟩ := e
    cases c <;> simp [Shade.touch] at t
  · exact e

theorem Vertex.adj_irrefl {A : Board} {J : Jobs} (hA : A.Irrefl) (hJ : J.Irrefl) :
    ∀ x : Vertex A J, ¬ Vertex.adj x x
  | .body x, h => hA x h
  | .wall _, h => h rfl
  | .job v, h => hJ v h

end Lax334601Proofs.CW7

namespace Lax334601Proofs.CW7.Ordinary
open Vertex

variable {B : ℕ} {A : Board} {J : Jobs}

namespace Loc

theorem inside_symm (sA : A.Symm) (sJ : J.Symm) {v w : Loc A J} (h : inside v w) : inside w v := by
  rcases v with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    rcases w with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [inside] at h ⊢ <;>
    first
      | exact Vertex.adj_symm sA sJ _ _ h
      | exact h

theorem inside_irrefl (iA : A.Irrefl) (iJ : J.Irrefl) (v : Loc A J) : ¬ inside v v := by
  rcases v with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp only [inside] <;>
    first
      | exact Vertex.adj_irrefl iA iJ _
      | (simp [cyc])

end Loc

theorem adj_same {i : Fin B} {v w : Loc A J} : adj (i, v) (i, w) ↔ Loc.inside v w := by
  simp [adj]

theorem adj_lt {i j : Fin B} (h : i < j) {v w : Loc A J} : adj (i, v) (j, w) ↔ later i v j w := by
  simp [adj, h.ne, h]

theorem adj_gt {i j : Fin B} (h : j < i) {v w : Loc A J} : adj (i, v) (j, w) ↔ later j w i v := by
  simp [adj, h.ne', not_lt.mpr h.le]

theorem adj_symm (sA : A.Symm) (sJ : J.Symm) {x y : V B A J} (h : adj x y) : adj y x := by
  obtain ⟨i, v⟩ := x
  obtain ⟨j, w⟩ := y
  rcases lt_trichotomy i j with c | rfl | c
  · exact (adj_gt c).mpr ((adj_lt c).mp h)
  · exact adj_same.mpr (Loc.inside_symm sA sJ (adj_same.mp h))
  · exact (adj_lt c).mpr ((adj_gt c).mp h)

theorem adj_irrefl (iA : A.Irrefl) (iJ : J.Irrefl) (x : V B A J) : ¬ adj x x := by
  obtain ⟨i, v⟩ := x
  rw [adj_same]
  exact Loc.inside_irrefl iA iJ v

/-- The ordinary graph as a simple graph. -/
def graph (sA : A.Symm) (sJ : J.Symm) (iA : A.Irrefl) (iJ : J.Irrefl) : SimpleGraph (V B A J) where
  Adj := adj
  symm := ⟨fun _ _ h => adj_symm sA sJ h⟩
  loopless := ⟨adj_irrefl iA iJ⟩

end Lax334601Proofs.CW7.Ordinary
