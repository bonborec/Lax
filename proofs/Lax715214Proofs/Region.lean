import Lax715214Proofs.Boundary
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A common set of marks for the (oriented) boundary edges of one
auxiliary region. We use loose constant bounds throughout. -/

namespace Lax715214Proofs.Aux
open Finset Classical Lax528502 Lax528502.Fringes Lax228581.TwinWidth
open Lax528502Proofs.PartitionStages Lax528502Proofs.RedMerges Lax528502Proofs.FringeTrace
open Lax528502Proofs.FringeLocal Lax528502Proofs.FringeLift Lax528502Proofs.RedComponents
open Lax528502Proofs.Receivers Lax528502Proofs.AuxiliaryParts
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {S : PartitionSequence G 2} {i j k t : ℕ} {M N A B C D F T U R X : Finset α}

theorem group_size (hi : i ≤ S.stepCount) (r : R ∈ S.partition i) :
    (group G (S.partition i) R).card ≤ 4 := by
  rcases classify r (fun _ h => S.redDegree_le i hi h) with e|⟨B,A,C,l,u,v,n,a,c⟩
  · exact e.1
  let f : Fan G (S.partition i) B A C := ⟨u,v,n,a,c⟩
  have sub : group G (S.partition i) R ⊆ {B,A,C} := by
    intro D hd
    have link := (linked_symm l).trans (mem_group.mp hd).2
    rcases (f.links hi).mp link with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  have h := card_insert_le B ({A,C} : Finset _)
  have k := card_insert_le A ({C} : Finset _)
  rw [card_singleton] at k
  exact (card_le_card sub).trans (by omega)

def vicinity (S : PartitionSequence G 2) (i : ℕ) (R : Finset α) :=
  (group G (S.partition i) R).biUnion fun A => insert A (redNeighbors G (S.partition i) A)

theorem vicinity_card (hi : i ≤ S.stepCount) (r : R ∈ S.partition i) :
    (vicinity S i R).card ≤ 12 := by
  apply le_trans (card_biUnion_le_card_mul _ _ 3 ?_)
  · exact Nat.mul_le_mul_right _ (group_size hi r)
  intro A ha
  have a := (mem_group.mp ha).1
  exact (card_insert_le _ _).trans (Nat.succ_le_succ (by
    rw [red_count a];exact S.redDegree_le _ hi a))

theorem vicinity_mem (hi : i ≤ S.stepCount) (a : A ∈ S.partition i)
    {x : α} (xa : x ∈ A) (hx : x ∈ region S i R) : A ∈ vicinity S i R := by
  obtain ⟨D,d,l⟩ := mem_region.mp hx
  refine mem_biUnion.mpr ⟨D,mem_group.mpr ⟨receiver_mem d,l⟩,?_⟩
  rcases (receives_iff hi a xa).mp d with move|⟨rfl,_⟩
  · exact mem_insert_of_mem (mem_redNeighbors.mpr (red_symm move.1.1))
  exact mem_insert_self _ _

def Opp (S : PartitionSequence G 2) (i : ℕ) (R B C : Finset α) :=
  ¬(Linked G (S.partition i) R B ↔ Linked G (S.partition i) R C)

def Ready (S : PartitionSequence G 2) (i : ℕ) (R M : Finset α) :=
  ∀ B C, Selected G (S.partition i) B C → Opp S i R B C → Prepared S i B C M

theorem ready (hi : i ≤ S.stepCount) (r : R ∈ S.partition i) :
    ∃ M : Finset α, M.card ≤ 432 ∧ Ready S i R M := by
  have get (p : Finset α × Finset α) : ∃ M : Finset α, M.card ≤ 3 ∧
      (Selected G (S.partition i) p.1 p.2 → Prepared S i p.1 p.2 M) := by
    by_cases h : Selected G (S.partition i) p.1 p.2
    · obtain ⟨M,card,h'⟩ := prepare hi h
      exact ⟨_,card,fun _ => h'⟩
    exact ⟨∅,by simp,fun k => False.elim (h k)⟩
  choose f hf prep using get
  let A := vicinity S i R
  let M := (A ×ˢ A).biUnion f
  have le : A.card ≤ 12 := vicinity_card hi r
  refine ⟨M,(card_biUnion_le_card_mul _ _ 3 (fun p _ => hf p)).trans ?_,?_⟩
  · rw [card_product]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul le le)
  intro B C s opp
  have both {B C} (l : Linked G (S.partition i) R B) (e : Fringes.Red G (S.partition i) B C) :
      B ∈ A ∧ C ∈ A := by
    have h := mem_group.mpr ⟨e.1,l⟩
    exact ⟨mem_biUnion.mpr ⟨B,h,mem_insert_self _ _⟩,
      mem_biUnion.mpr ⟨B,h,mem_insert_of_mem (mem_redNeighbors.mpr e)⟩⟩
  have mem : (B,C) ∈ A ×ˢ A := by
    apply mem_product.mpr
    by_cases l : Linked G (S.partition i) R B
    · exact both l s.1
    have c := by_contra fun nc => opp (iff_of_false l nc)
    exact (both c (red_symm s.1)).symm
  exact (prep (B,C) s).mono fun _ h => mem_biUnion.mpr ⟨_,mem,h⟩

/-- A vertex differs from its container exactly when sent across the
boundary. All vertices in that fringe then have the same actual side. -/
def Flip (S : PartitionSequence G 2) (i : ℕ) (R B : Finset α) (x : α) :=
  ¬(x ∈ region S i R ↔ Linked G (S.partition i) R B)

theorem sent (hi : i ≤ S.stepCount) (b : B ∈ S.partition i) {x : α} (xb : x ∈ B)
    (h : Flip S i R B x) :
    ∃ C, Sends S i x B C ∧ Opp S i R B C := by
  obtain ⟨C,c⟩ := receiver_exists S hi x
  rcases (receives_iff hi b xb).mp c with s|⟨rfl,_⟩
  · exact ⟨C,s,fun e => h ((receiver_region hi c).trans e.symm)⟩
  exact False.elim (h (receiver_region hi c))

theorem actual (hi : i ≤ S.stepCount) (s : Selected G (S.partition i) B C)
    (fb : fringe G S i B C ⊆ B) {x : α} (hx : x ∈ fringe G S i B C) :
    x ∈ region S i R ↔ Linked G (S.partition i) R C :=
  receiver_region hi ⟨B,s.1.1,fb hx,.inl ⟨s,hx⟩⟩

end
end Lax715214Proofs.Aux
