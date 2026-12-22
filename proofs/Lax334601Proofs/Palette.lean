import Lax334601Proofs.Chain
import Lax334601Proofs.Build
import Lax334601Proofs.Order
import Lax334601Proofs.Size

namespace Lax334601Proofs.Upper

set_option genSizeOfSpec false
set_option genInjectivity false

open Lax334601Proofs.Indexing Body Role Vertex Reduction Atom Build Chain
open Scene
variable {A : Instance} {o : Order A} {a b : Piece A} {i j k r c : ℕ} {x y : Name}

private theorem ranges {α : Type} (n : ℕ) (f : ℕ → List α) (nd : ∀ i, (f i).Nodup)
    (disj : ∀ i j x, x ∈ f i → x ∈ f j → i = j) :
    ((List.range n).flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => nd i,List.nodup_range.pairwise_of_forall_ne ?_⟩
  exact fun i _ j _ ne => List.disjoint_left.mpr fun x hi hj => ne (disj i j x hi hj)

theorem vertices_nd (A : Instance) : (vertices A).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_,?_,?_⟩
  · apply ranges
    · intro i
      apply List.Nodup.map (fun _ _ h => (Vertex.clock.inj h).2)
      unfold clockGroup
      dsimp only
      split_ifs <;> decide
    · simp [List.mem_map]; grind
  · apply ranges
    · intro i
      apply ranges
      · intro j
        exact List.Nodup.map (fun _ _ h => (Vertex.item.inj h).2.2) (by decide)
      · simp [List.mem_map]; grind
    · simp [List.mem_flatMap,List.mem_map]; grind
  · simp [List.mem_flatMap,List.mem_map]; grind

theorem block_nd (A : Instance) : (block A).Nodup := by
  have hn := (vertices_nd A).map (f := Atom.body) (fun _ _ h => Atom.body.inj h)
  simp only [block,List.nodup_append,hn,true_and,show (roles.map dummy).Nodup by decide,
    show (tests.map probe).Nodup by decide, List.nodup_singleton]
  simp [List.mem_map]; grind

theorem output_nd (A : Instance) : (output A).Nodup := by
  apply ranges
  · intro i
    exact (block_nd A).map (fun _ _ h => (Prod.mk.inj h).2)
  · simp [List.mem_map]; grind

attribute [local irreducible] Reduction.output

def world (A : Instance) : World Name where
  n := (output A).length
  name := (output A).get
  inj := fun _ _ e => (output_nd A).get_inj_iff.mp e
  edge := adjacent A
  symm := adjacent_symm A _ _
  irrefl v := by
    simp [adjacent,across]
    cases v.2 <;> simp [within]
    rename_i z
    cases z <;> simp [edge]

/-- At each union we can reuse the six non-base colors in different ways. -/
inductive Shade
  | base (g : Role)
  | token (t : Bool)
  | reader
  | path
  | fresh (t : Bool)
  deriving DecidableEq
open Shade

def swatches : List Shade :=
  roles.map base ++ [token false,token true,reader,path,fresh false,fresh true]

theorem swatch (u : Shade) : u ∈ swatches := by
  cases u with
  | base g => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,role_in g,rfl⟩)
  | reader | path => decide
  | token t | fresh t => cases t <;> decide

def code (u : Shade) : Label := ⟨swatches.idxOf u,List.idxOf_lt_length_iff.mpr (swatch u)⟩

theorem code_inj : Function.Injective code := fun u _ eq =>
  (List.idxOf_inj (swatch u)).mp (congrArg Fin.val eq)

def role (A : Instance) (x : Name) := (signature A x.2).1
def basic (A : Instance) (x : Name) := base (role A x)

def beforeCopy (A : Instance) (c : ℕ) (x : Name) := x.1 < c ∧ x.2 ∈ block A
def seed (A : Instance) (c : ℕ) (x : Name) :=
  beforeCopy A c x ∨ ∃ g, x = (c,dummy g)

def bv (c : ℕ) (v : Vertex) : Name := (c,body v)

theorem same (A : Instance) (c : ℕ) (v w : Vertex) :
    (world A).edge (bv c v) (bv c w) ↔ edge A v w := by
  change adjacent A _ _ ↔ _
  simp [adjacent,bv,across,within,layer]

theorem seed_edge (hx : seed A c x) (v : Vertex) :
    (world A).edge (bv c v) x ↔ role A x ∈ (sig A v).2 := by
  change adjacent A _ _ ↔ _
  rcases hx with ⟨lt,_⟩|⟨g,rfl⟩
  · simp [bv,adjacent,across,ne_of_gt lt,ne_of_lt lt,lt,not_lt_of_ge lt.le,role,signature]
  · simp [bv,adjacent,across,within,layer,signature,role]

end Lax334601Proofs.Upper
