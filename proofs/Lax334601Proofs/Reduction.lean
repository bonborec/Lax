import Mathlib.Combinatorics.SimpleGraph.Basic
import Lax334601Proofs.Body

/-!
Each copy consists of dummies, the body, ordinary probes and one
universal probe. Between layers or copies the later vertex specifies
which earlier roles it sees.
-/
namespace Lax334601Proofs.Reduction

set_option genSizeOfSpec false

open Lax334601Proofs.Indexing Body Role

def tests : List (List Role) :=
  (roles.tail.map fun r => [r]) ++
  ([b3,b4,f1,f2,f3,c1,c2].map fun r => [b2,r])

inductive Atom
  | dummy (g : Role)
  | body (v : Vertex)
  | probe (T : List Role)
  | universal
  deriving DecidableEq

def block (A : Instance) :=
  roles.map Atom.dummy ++ (vertices A).map Atom.body ++
    tests.map Atom.probe ++ [.universal]

def layer : Atom → Nat
  | .dummy _ => 1
  | .body _ => 2
  | .probe _ => 3
  | .universal => 4

def signature (A : Instance) : Atom → Role × List Role
  | .dummy g => (g,[])
  | .body v => sig A v
  | .probe T => (b1,T)
  | .universal => (b1,roles)

abbrev Name := Nat × Atom

def output (A : Instance) : List Name :=
  (List.range 137).flatMap fun c => (block A).map fun v => (c,v)

def across (A : Instance) (x y : Name) : Prop :=
  (x.1 < y.1 ∨ (x.1 = y.1 ∧ layer x.2 < layer y.2)) ∧
  (signature A x.2).1 ∈ (signature A y.2).2

def within (A : Instance) : Atom → Atom → Prop
  | .body v,.body w => edge A v w
  | _,_ => False

def adjacent (A : Instance) (x y : Name) : Prop :=
  across A x y ∨ across A y x ∨ (x.1 = y.1 ∧ within A x.2 y.2)

theorem edge_symm (A : Instance) (x y : Vertex) : edge A x y → edge A y x := by
  cases x <;> cases y <;> simp only [edge]
  · split_ifs <;> first | assumption | omega | grind
  · exact id
  · exact id
  · grind

theorem adjacent_symm (A : Instance) (x y : Name) : adjacent A x y → adjacent A y x := by
  rintro (h|h|⟨he,h⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · refine Or.inr (Or.inr ⟨he.symm, ?_⟩)
    revert h
    cases x.2 <;> cases y.2 <;> simp [within]
    exact edge_symm A _ _

def graph (A : Instance) : SimpleGraph (Fin (output A).length) where
  Adj i j := adjacent A ((output A).get i) ((output A).get j)
  symm := ⟨fun _ _ => adjacent_symm A _ _⟩
  loopless := by
    constructor
    intro i
    generalize (output A).get i = v
    simp [adjacent, across]
    cases v.2 <;> simp [within]
    rename_i z
    cases z <;> simp [edge]

end Lax334601Proofs.Reduction
