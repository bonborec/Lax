import Lax334601Proofs.Member.Correct
import Lax334601Proofs.Member.Verify
import Lax334601Proofs.Ram.Simulation

/-!
Membership in NP. The certificate is a list of partition-tree nodes with fewer than twice as
many nodes as vertices. The verifier is evaluated by the RAM, whose simulation gives the
polynomial-time Turing machine.
-/

namespace Lax334601Proofs.Member

set_option autoImplicit false

open Machine Lax334601.Recognition Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime
open Lax434930.Certificates Lax334601Proofs.Transfer.Bits Turing

theorem natBits_bit (w : Word) (i : ℕ) : word (natBits w) i ≤ 1 := by
  unfold word natBits
  rw [List.getElem?_map]
  cases w[i]? with
  | none => simp
  | some b => cases b <;> simp

/-- The language of the verifier. -/
def Verifier (k : ℕ) : Language := {w | Accept k (natBits w)}

open Classical in
/-- The verifier's decision. -/
noncomputable def decideV (k : ℕ) (w : Word) : Bool := decide (Accept k (natBits w))

theorem verifier_poly (k : ℕ) :
    Nonempty (TM2ComputableInPolyTime id Computability.encodeBool (decideV k)) := by
  have h := (accept_test (Context.root natBits natBits_bit) k).emit
  obtain ⟨p, c, d, _, run⟩ := finish h
  obtain ⟨T⟩ := Simulation.simulate id (fun w => Computability.encodeBool (decideV k w)) p c d
    (by
      intro a w hw
      have e : natBits (Computability.encodeBool (decideV k a)) =
          [flag (Accept k (natBits a))] := by
        show [if decideV k a = true then 1 else 0] = _
        classical
        unfold decideV
        by_cases hA : Accept k (natBits a)
        · rw [flag_yes hA, if_pos (by simpa using hA)]
        · rw [flag_no hA, if_neg (by simpa using hA)]
      rw [e]
      exact run a w hw)
  exact ⟨⟨T.toTM2ComputableAux, T.time, T.outputsFun⟩⟩

theorem verifier_mem (k : ℕ) : Verifier k ∈ P :=
  ⟨decideV k, fun w => by classical simp [decideV, Verifier], verifier_poly k⟩

/-- The polynomial bounding the certificate length. -/
noncomputable def lengthBound (k : ℕ) : Polynomial ℕ :=
  (1 + 2 * Polynomial.X * (3 + 3 * Polynomial.X)) * (2 * Polynomial.X + Polynomial.C (k + 1))

theorem lengthBound_eval (k L : ℕ) : (lengthBound k).eval L = bound k L := by
  simp [lengthBound, bound]
  ring

/-- Clique-width at most `k` is in NP: guess a partition tree, equivalently a `k`-expression. -/
theorem membership (k : ℕ) : CliqueWidthAtMost k ∈ NP := by
  refine ⟨Verifier k, verifier_mem k, lengthBound k, fun x => ?_⟩
  rw [correct, lengthBound_eval]
  rfl

end Lax334601Proofs.Member
