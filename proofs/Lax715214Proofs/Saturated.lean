import Lax528502Proofs.AuxiliaryParts

/-! Following a fixed saturated part. At each step both old neighbors
have different images. These exhaust its red neighborhood. -/

namespace Lax715214Proofs.Aux
open Finset Classical Lax528502 Lax528502.Fringes Lax228581.TwinWidth
open Lax528502Proofs.PartitionStages Lax528502Proofs.RedMerges Lax528502Proofs.FringeTrace
open Lax528502Proofs.FringeLocal Lax528502Proofs.FringeLift Lax528502Proofs.RedComponents
open Lax528502Proofs.Receivers Lax528502Proofs.AuxiliaryParts
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    {S : PartitionSequence G 2} {i j k t : ℕ} {M N A B C D F T U R X : Finset α}

omit [Fintype α] [DecidableEq α] in
def Mark (M T : Finset α) := ∃ x ∈ T, x ∈ M

omit [Fintype α] [DecidableEq α] in
theorem Mark.mono (h : Mark M T) (mn : M ⊆ N) (tu : T ⊆ U) : Mark N U := by
  obtain ⟨x,hx,k⟩ := h
  exact ⟨x,tu hx,mn k⟩

omit [Fintype α] in
theorem carry {P Q : Finset (Finset α)} (m : Step G P Q)
    (a : T ∈ P) (b : T ∈ Q) (h : redDegree G P T = 2) (l : redDegree G Q T = 2)
    (ok : ∀ U, Fringes.Red G P T U → Mark M U) :
    ∀ U, Fringes.Red G Q T U → Mark M U := by
  have eq : m.image T = T :=
    ancestor_eq m.newParts (m.image_mem a) b (m.old.nonempty _ a) (subset_parent _ _ _) Subset.rfl
  have ne {U} (r : Fringes.Red G P T U) : m.image T ≠ m.image U := by
    intro e
    have le : U ⊆ m.image U := subset_parent _ _ _
    rw [← e,eq] at le
    exact r.2.2.1 (ancestor_eq m.old a r.2.1 (m.old.nonempty _ r.2.1) le Subset.rfl)
  obtain ⟨X,Y,x,y,xy⟩ := neighbors_of_two a h
  have rx : Fringes.Red G Q T (m.image X) := eq ▸ m.red_image x (ne x)
  have ry : Fringes.Red G Q T (m.image Y) := eq ▸ m.red_image y (ne y)
  have diff := m.no_collapsed_neighbors x y xy (by rw [eq]; exact l)
  intro U r
  rcases neighbor_cases l.le rx ry diff r with rfl|rfl
  · exact (ok _ x).mono Subset.rfl (subset_parent _ _ _)
  · exact (ok _ y).mono Subset.rfl (subset_parent _ _ _)

theorem carry_to (hj : j ≤ S.stepCount) (kj : k ≤ j)
    (fixed : ∀ l, k ≤ l → l ≤ j → T ∈ S.partition l ∧ redDegree G (S.partition l) T = 2)
    (ok : ∀ U, Fringes.Red G (S.partition k) T U → Mark M U) :
    ∀ U, Fringes.Red G (S.partition j) T U → Mark M U := by
  induction j,kj using Nat.le_induction with
  | base => exact ok
  | succ j le ih =>
    obtain ⟨a,h⟩ := fixed _ le (Nat.le_succ j)
    obtain ⟨b,l⟩ := fixed _ (by omega) le_rfl
    exact carry (atStage S j hj) a b h l
      (ih (by omega) fun x p q => fixed x p (Nat.le_succ_of_le q))

/-- Before the stopping time, a red neighbor of a subpart of a
nonempty fringe belongs to the fringe or the other final container. -/
theorem inside_neighbor (hk : k ≤ S.stepCount) (jk : j ≤ k) (tf : T ⊆ F)
    (r : Fringes.Red G (S.partition k) F D) (dc : D ⊆ C)
    (h : redDegree G (S.partition k) F = 1) (e : Fringes.Red G (S.partition j) T U) :
    U ⊆ F ∨ U ⊆ C := by
  obtain ⟨A,a,ua⟩ := refines S jk hk e.2.1
  by_cases eq : F = A
  · exact .inl (eq.symm ▸ ua)
  have fa : Fringes.Red G (S.partition k) F A :=
    ⟨r.1,a,eq,fun c => e.2.2.2 (homogeneous_sub c tf ua)⟩
  exact .inr (ua.trans ((only_neighbor fa r h).symm ▸ dc))

end
end Lax715214Proofs.Aux
