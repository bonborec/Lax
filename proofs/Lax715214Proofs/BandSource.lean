import Lax715214Proofs.BandGridSat
import Lax715214Proofs.BandSound
import Lax715214Proofs.BandFinish
import Lax528502Proofs.SatOccurrences

namespace Lax715214Proofs.Band

open Lax528502Proofs SatMarks SatOccurrences RailPaths RailNumbering
open Lax429075.Satisfiability Lax434930.PolynomialTime Lax228581.TwinWidth
open scoped Classical

def both (ts : List Tag) (a : ℕ) :=
  ∃ i : Fin (slots ts), occurs ts a i.val true ∧ occurs ts a i.val false

/-- Column zero witnesses tautological clauses. Each other column holds
at most one sign of the corresponding variable. -/
noncomputable def sign (ts : List Tag) (a b : ℕ) :=
  if b = 0 then (if both ts a then some true else none)
  else if occurs ts a (b-1) true then some true
  else if occurs ts a (b-1) false then some false else none

noncomputable def board (ts : List Tag) : Board :=
  ⟨slots ts,slots ts + 1,Nat.succ_pos _,Nat.succ_pos _,sign ts⟩

theorem board_iff (ts : List Tag) :
    (∃ ρ, Sat (board ts).spec ρ) ↔ Satisfied (relation ts) := by
  rw [Board.assignment_iff]
  change (∃ x : Fin (slots ts+1) → Bool, ∀ a : Fin (slots ts),
    ∃ b : Fin (slots ts+1), sign ts a b = some (x b)) ↔
    ∃ y : Fin (slots ts) → Bool, ∀ a : Fin (slots ts),
    ∃ i : Fin (slots ts), occurs ts a i (y i)
  constructor
  · rintro ⟨x,h⟩
    refine ⟨fun i => x i.succ,fun a => ?_⟩
    obtain ⟨b,hb⟩ := h a
    cases b using Fin.cases with
    | zero =>
      have t : both ts a := by
        by_contra ht
        simp [sign,ht] at hb
      obtain ⟨i,p,q⟩ := t
      exact ⟨i,by dsimp only; cases x i.succ <;> assumption⟩
    | succ i =>
      refine ⟨i,?_⟩
      simp only [sign,Fin.val_succ,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel] at hb
      split_ifs at hb <;> grind
  · rintro ⟨y,h⟩
    refine ⟨Fin.cases true y,fun a => ?_⟩
    by_cases t : both ts a
    · exact ⟨0,by simp [sign,t]⟩
    obtain ⟨i,hi⟩ := h a
    refine ⟨i.succ,?_⟩
    simp only [sign,Fin.val_succ,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,Fin.cases_succ]
    cases e : y i
    · rw [e] at hi
      have neg : ¬ occurs ts a i true := fun p => t ⟨i,p,hi⟩
      simp [neg,hi]
    · rw [e] at hi
      simp [hi]

theorem source_iff (w : Word) :
    w ∈ SAT ↔ HasTwinWidthAtMost (graph (board (parse w)).spec) 16383 := by
  rw [← routable_iff_sat,instanceOfWord,routable_iff,← board_iff]
  exact ⟨fun ⟨_,h⟩ => complete h, sound _⟩

end Lax715214Proofs.Band
