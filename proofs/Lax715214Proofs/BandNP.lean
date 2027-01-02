import Lax715214Proofs.BandTests
import Lax715214Proofs.BandWitness

namespace Lax715214Proofs.Band.Check

open Lax228581.TwinWidth Lax715214.BandwidthHardness
open Lax434930.PolynomialTime Lax434930.NondeterministicPolynomialTime Lax434930.Certificates
open Lax528502Proofs Lax528502Proofs.PartitionStages Lax528502Proofs.CertificateTape
open Lax528502Proofs.CertificateLength Lax528502Proofs.BitParsing
open Lax528502.ContractionInput
open Lax528502.ColoringInstances (binary)

def verifier : Language := {w | Valid (readPair w)}

theorem verifier_poly : verifier ∈ P := by
  classical
  let verdict (w : Word) := decide (Valid (readPair w))
  refine ⟨verdict,fun w => by simp [verdict,verifier],BinaryBridge.decision_from polynomial
    (FiniteQueries.bit_poly Test.test) verdict ?_⟩
  intro w
  rw [FiniteQueries.bit_value,Test.correct]
  by_cases h : Valid (readPair w) <;> simp [verdict,h]

theorem read_pair (x y : Word) : readPair (pair x y) = unpack x y := by
  rw [readPair,unpair_pair]; rfl

theorem membership : recognition ∈ NP := by
  open Polynomial in
    refine ⟨verifier,verifier_poly,2*(((X+1)*(X*X)+1)*(X+C 32766+1)),?_⟩
  intro x
  constructor
  · rintro ⟨n,G,rfl,b,⟨S⟩⟩
    obtain ⟨ys,size,ok⟩ := complete G b S
    refine ⟨binary ys,?_,?_⟩
    · have h := stage_count S (i := S.stepCount) le_rfl
      rw [Fintype.card_fin] at h
      have z := binary_lower (graph (Equiv.refl _) G)
      simp only [graph,List.length_cons,MatrixRead.matrix_length] at z
      have nle : n ≤ (binary (graph (Equiv.refl _) G)).length := by
        have := Nat.le_mul_self n
        unfold graph
        omega
      have mle := le_trans (show S.stepCount ≤ n by omega) nle
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one,
        Polynomial.eval_X,Polynomial.eval_C]
      exact size.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul
        (Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ mle) (Nat.mul_le_mul nle nle)))
        (Nat.succ_le_succ (Nat.add_le_add_right mle _))))
    · change Valid (readPair (pair (binary (graph (Equiv.refl _) G)) (binary ys)))
      rw [read_pair,unpack,parse_binary,parse_binary]
      exact ok
  · rintro ⟨y,_,ok⟩
    change Valid (readPair (pair x y)) at ok
    rw [read_pair,unpack] at ok
    cases hx : parse x with
    | none => rw [hx] at ok; exact (empty ok).elim
    | some xs =>
      cases hy : parse y with
      | none => rw [hx,hy] at ok; exact (empty ok).elim
      | some ys =>
        rw [hx,hy] at ok
        obtain ⟨n,G,rfl,b,t⟩ := sound xs ys ok
        exact ⟨n,G,(parse_sound hx).symm,b,t⟩

end Lax715214Proofs.Band.Check
