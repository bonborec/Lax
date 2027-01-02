import Lax715214Proofs.BandAssembly

namespace Lax715214Proofs.Band.Board

open Role BandwidthGrid Finset
open scoped Classical

variable (B : Board)

def encode : Variable B.rows B.cols → Var B.total
  | .copy a b => B.name (B.box a b) copy
  | .accumulated a b => B.name (B.box a b) accum

theorem encode_inj : Function.Injective B.encode := by
  intro u v e
  cases u <;> cases v <;> simp [encode,name,index,prefixBit] at e ⊢
  all_goals exact B.box_inj e

theorem below_eq (a : Fin B.rows) (b : Fin B.cols) (h : a.val+1 < B.rows) :
    B.name (B.box a b) below = B.name (B.box ⟨a.val+1,h⟩ b) copy := by
  have := B.box_bounds a b
  simp [name,index,prefixBit,Fin.ext_iff]
  simp only [box,Nat.succ_mul] at *
  omega

theorem previous_eq (a : Fin B.rows) (b : Fin B.cols) (h : 0 < b.val) :
    B.name (B.box a b) previous = B.name (B.box a ⟨b.val-1,by omega⟩) accum := by
  simp [name,index,prefixBit,Fin.ext_iff,box]
  omega

def Met (ρ : Var B.total → Bool) (c : Cell B.total) (p : Pattern) : Prop :=
  p.Nonempty → ∃ l ∈ p, ρ (B.name c l.1) = l.2

theorem sat_iff_met (ρ : Var B.total → Bool) :
    Sat B.spec ρ ↔ ∀ (a : Fin B.rows) (b : Fin B.cols) (k : Fin 4),
      B.Met ρ (B.box a b) (B.rowPattern a b k) := by
  have e (i : Layer B.total) :
      ((B.spec.clause i).Nonempty → ∃ l ∈ B.spec.clause i, ρ l.1 = l.2.2) ↔
        B.Met ρ (cell i) (B.contents (cell i) (localLayer i)) := by
    simp only [spec,clauses,image_nonempty,exists_mem_image,literal,Met]
  simp only [Sat,e]
  constructor
  · intro h a b k
    simpa only [cell_layer,local_layer,contents_box] using h (layer (B.box a b) k)
  · intro h i
    by_cases ha : B.Active (cell i)
    · obtain ⟨a,b,eq⟩ := B.of_active _ ha
      rw [eq,contents_box]
      exact h _ _ _
    · simp [Met,contents,ha]

set_option maxHeartbeats 800000 in
theorem met_iff_clause (ρ : Var B.total → Bool) (a : Fin B.rows) (b : Fin B.cols) (k : Fin 4) :
    B.Met ρ (B.box a b) (B.rowPattern a b k) ↔
      ∀ clause, cellClauses a b (B.sign a b) k = some clause →
        ClauseHolds (ρ ∘ B.encode) clause := by
  unfold rowPattern pattern cellClauses
  simp only [decide_eq_true_eq]
  split_ifs
  all_goals simp [Met,ClauseHolds,encode,exists_or,or_and_right]
  all_goals try rw [B.below_eq a b (by assumption)]
  all_goals try rw [B.previous_eq a b (by assumption)]
  all_goals cases B.sign a b <;> simp
  all_goals grind

theorem sat_iff (ρ : Var B.total → Bool) :
    Sat B.spec ρ ↔ Holds (fun a b => B.sign a b) (ρ ∘ B.encode) := by
  simp only [sat_iff_met,met_iff_clause,Holds]

theorem assignment_iff :
    (∃ ρ, Sat B.spec ρ) ↔
      ∃ x : Fin B.cols → Bool, ∀ a : Fin B.rows, ∃ b : Fin B.cols, B.sign a b = some (x b) := by
  rw [← clauses_iff B.tall B.wide (fun a b => B.sign a b)]
  constructor
  · rintro ⟨ρ,h⟩
    exact ⟨_,(B.sat_iff ρ).mp h⟩
  · rintro ⟨x,h⟩
    refine ⟨Function.extend B.encode x (fun _ => false), (B.sat_iff _).mpr ?_⟩
    have e : (Function.extend B.encode x (fun _ => false)) ∘ B.encode = x :=
      funext (fun z => B.encode_inj.extend_apply _ _ z)
    rwa [e]

end Lax715214Proofs.Band.Board
