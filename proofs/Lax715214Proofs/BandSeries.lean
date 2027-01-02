import Lax715214Proofs.BandCover

namespace Lax715214Proofs.Band

open Lax228581.TwinWidth Lax528502.Fringes
open Lax528502Proofs.PartitionStages Lax528502Proofs.SequenceRelations
open Finset
open scoped Classical

variable {V X : Type} {E R U T : Rel V} {d m : ℕ}

theorem rel_ext {R U : Rel V} (h : same R U) : R = U :=
  funext fun x => funext fun y => propext (h x y)

/-- A relational representation of the certificate at any width. -/
structure Series (E : Rel V) (d : ℕ) (R : ℕ → Rel V) (m : ℕ) : Prop where
  starts : same (R 0) Eq
  ends : ∀ x y, R m x y
  steps : ∀ i < m, merges (R i) (R (i+1))
  degrees : ∀ i ≤ m, Fits E (R i) d

variable [Fintype V] [DecidableEq V]
theorem series_of (G : SimpleGraph V) (S : PartitionSequence G d) :
    Series G.Adj d (fun i => within (S.partition i)) S.stepCount := by
  refine ⟨by rw [S.starts]; exact initial_iff,(end_iff (stages S le_rfl)).mp S.ends,?_,
    fun i hi => (fits_within (stages S hi)).mpr fun _ h => S.redDegree_le i hi h⟩
  intro i hi
  have p := stages S hi.le
  obtain ⟨A,ha,B,hb,ne,step⟩ := S.step_merges i hi
  obtain ⟨a,ax⟩ := p.nonempty A ha
  obtain ⟨b,by'⟩ := p.nonempty B hb
  exact ⟨a,b,fun h => ne ((within_eq p ha hb ax by').mp h),step ▸ merge_relation p ha hb ax by'⟩

theorem sequence_of {G : SimpleGraph V} {R : ℕ → Rel V} {m : ℕ} (h : Series G.Adj d R m) :
    ∃ S : PartitionSequence G d, S.stepCount = m ∧ ∀ i ≤ m, same (R i) (within (S.partition i)) := by
  classical
  have first : R 0 = within (singletonPartition V) :=
    rel_ext fun x y => (h.starts x y).trans (initial_iff x y).symm
  have startP : classes (R 0) = singletonPartition V := classes_eq initial fun x y => first ▸ Iff.rfl
  have advance {i : ℕ} (hi : i < m) (parts : Parts (classes (R i))) (eq : R i = within (classes (R i))) :
      ∃ A ∈ classes (R i), ∃ B ∈ classes (R i), A ≠ B ∧
        classes (R (i+1)) = merge (classes (R i)) A B ∧ R (i+1) = within (classes (R (i+1))) := by
    obtain ⟨a,b,ne,step⟩ := h.steps i hi
    obtain ⟨A,ha,ax⟩ := parts.cover a
    obtain ⟨B,hb,by'⟩ := parts.cover b
    have changed : R (i+1) = within (merge (classes (R i)) A B) := rel_ext fun x y =>
      (step x y).trans ((congrArg (fun U => joined U a b x y) eq).to_iff.trans
        (merge_relation parts ha hb ax by' x y).symm)
    have merged := classes_eq (parts.merge ha hb) (R := R (i+1)) (fun x y => by rw [changed])
    refine ⟨A,ha,B,hb,fun ab => ne ?_,merged,merged.symm ▸ changed⟩
    exact eq ▸ (within_eq parts ha hb ax by').mpr ab
  have valid (i) (hi : i ≤ m) : Parts (classes (R i)) ∧ R i = within (classes (R i)) := by
    induction i with
    | zero => rw [startP]; exact ⟨initial,first⟩
    | succ i ih =>
      obtain ⟨parts,eq⟩ := ih (by omega)
      obtain ⟨A,ha,B,hb,_,next,ok⟩ := advance hi parts eq
      exact ⟨next.symm ▸ parts.merge ha hb,ok⟩
  refine ⟨{ stepCount := m
            partition := fun i => classes (R i)
            starts := startP
            ends := (end_iff (valid m le_rfl).1).mpr (by simpa only [← (valid m le_rfl).2] using h.ends)
            step_merges := ?_
            redDegree_le := ?_ },rfl,fun i hi x y => by rw [← (valid i hi).2]⟩
  · intro i hi
    obtain ⟨A,ha,B,hb,ne,merged,_⟩ := advance hi (valid i hi.le).1 (valid i hi.le).2
    exact ⟨A,ha,B,hb,ne,merged⟩
  · intro i hi A ha
    exact (fits_within (valid i hi).1).mp (by simpa only [← (valid i hi).2] using h.degrees i hi) _ ha

end Lax715214Proofs.Band
