import Lax715214Proofs.BulkSite
import Lax715214Proofs.Pruning

/-! Case split for inserting a deleted branch. V is the old vertex set,
T the deleted branch, and j the last time used in the insertion. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V : Vertices}

structure Scene (H : History E V) (S T J : Vertices) (bags L : Family) (j : ℕ) : Prop where
  full : H.Full
  hit : Hits E V bags
  sv : S ⊆ V
  apart : Disjoint V T
  fresh : Disjoint (V ∪ T) J
  slots : J.card = 10
  comp : T ∈ comps E ((V ∪ T) \ S)
  nbr : nbhd E (V ∪ T) T = S
  varied : 1 < (supports E S T).card
  members : L ⊆ comps E (V \ S)
  exactNbr : ∀ D ∈ L, nbhd E V D = S
  equal : ∀ D ∈ L, profile E S J D bags = profile E S J T bags
  calm : Calm E S T (H.part j)

variable {S T J D X : Vertices} {bags L : Family} {j i : ℕ} {H : History E V}

theorem Scene.early (s : Scene H S T J bags L j) (h : i ≤ j) :
    Scene H S T J bags L i :=
  { s with calm := s.calm.earlier (H.refines h) }

theorem Scene.support (s : Scene H S T J bags L j) (d : D ∈ L) :
    supports E S D = supports E S T := congrArg Prod.fst (s.equal _ d)

theorem Scene.wait (s : Scene H S T J bags L j) :
    Reach E (singles (V ∪ T)) (H.part j ∪ singles T) := by
  apply s.calm.wait s.comp
  rw [union_sdiff_right,sdiff_eq_self_of_disjoint s.apart]
  exact H.fromStart j

theorem Scene.tail (s : Scene H S T J bags L j) : Finish E (H.part j) := by
  rcases le_total j H.len with l|l
  · exact ⟨_,H.segment l,s.full⟩
  rw [H.rest _ l]
  exact ⟨_,.start (H.width _),s.full⟩

def SimpleInsertion :=
  ∀ {E : Edges} {V S T J : Vertices} {bags L : Family} {H : History E V} {j : ℕ},
    Scene H S T J bags L j → SimpleSite H (V \ S) L j → Accept E (V ∪ T)

def PairInsertion :=
  ∀ {E : Edges} {V S T J D X Y R A B U : Vertices} {bags L : Family} {H : History E V} {i j : ℕ},
    Scene H S T J bags L j → D ∈ L → PairSite H (V \ S) D i j X Y R A B U → Accept E (V ∪ T)

def BulkInsertion :=
  ∀ {E : Edges} {V S T J : Vertices} {bags L : Family} {H : History E V} {j : ℕ},
    Scene H S T J bags L j → BulkSite H S L j → Accept E (V ∪ T)

theorem Scene.insert (s : Scene H S T J bags L j) (x : X ∈ H.part j)
    (mass : 250000 ≤ (near L X).card)
    (a : SimpleInsertion) (b : PairInsertion) (c : BulkInsertion) : Accept E (V ∪ T) := by
  by_contra no
  apply no
  apply c s
  apply bulk_site H s.calm s.sv s.members (fun D d => ⟨s.exactNbr _ d,s.support d⟩) s.varied x mass
  intro i l Y y
  by_contra! h
  rcases partial_alternative H sdiff_subset ((s.early l).calm.separated (H.parts i))
    s.members y h with ⟨k,u,m⟩|⟨k,u,r,D,d,A,B,C,U,Z,R,m⟩
  · exact no (a (s.early (u.trans l)) m)
  exact no (b (s.early (u.trans l)) d m)

end
end Lax715214Proofs
