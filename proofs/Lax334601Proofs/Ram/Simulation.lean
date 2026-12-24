import Lax334601Proofs.Ram.Transfer
import Lax759944.RamToTuringGenericTime

namespace Lax334601Proofs.Simulation

open Turing Polynomial Lax434930.PolynomialTime Lax808846.Ram
open Lax759944.BinaryWordEncoding Lax759944.RamPolytime
open Lax334601Proofs.Transfer Lax334601Proofs.Transfer.Bits

/-- Each bit occupies one RAM cell. The physical tape also carries its length. -/
theorem fit (x y : Word) (w : ℕ) (hw : (natBits x).length + 1 ≤ w) :
    FitsInWords w (((natBits x).length :: natBits x) ++ natBits y) := by
  have pow := Nat.lt_two_pow_self (n := w)
  intro v hv
  have bit (l : Word) (h : v ∈ natBits l) : v ≤ 1 := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    cases b <;> decide
  rcases List.mem_append.mp hv with h|h
  · rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := bit x h
      omega
  · have := bit y h
    omega

/-- Simulate on the image of the input encoding. No runtime guarantee on
malformed 3-Partition words is needed because the first reduction always
outputs a valid instance. -/
theorem simulate {α : Type} (inp out : α → Word) (p : Program) (c d : ℕ)
    (run : ∀ a w, c * ((natBits (inp a)).length+1)^d ≤ 2^w →
      ∃ t ≤ c * ((natBits (inp a)).length+1)^d,
        RunsTo w p ((natBits (inp a)).length :: natBits (inp a)) (natBits (out a)) t) :
    Nonempty (TM2ComputableInPolyTime inp id out) := by
  let B : Polynomial ℕ := C c * (X + 1)^d
  let W : Polynomial ℕ := X + 1 + B
  obtain ⟨H,width,time,hwidth,sim⟩ :=
    Lax759944.RamToTuringGenericTime.ramInTime_to_turingInPolynomialOverhead p W
  have middle : Nonempty (TM2ComputableInPolyTime (encode ∘ natBits ∘ inp)
      encode (natBits ∘ out)) := by
    refine ⟨{ toTM2ComputableAux := H, time := time.comp (X+B), outputsFun := ?_ }⟩
    intro a
    let x := natBits (inp a)
    let n := bitSize x
    have le : x.length ≤ n := by
      change x.length ≤ bitSize x
      suffices ∀ l : List ℕ, l.length ≤ bitSize l from this x
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [bitSize,encode,List.flatMap_cons,encodeNat,List.length_append,
          List.length_cons,List.length_map] at ih ⊢
        omega
    have bd : c * (x.length+1)^d ≤ B.eval n := by
      simp only [B,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have ew : W.eval n = n + 1 + B.eval n := by simp [W]
    have fits := fit (inp a) (out a) (W.eval n) (by change x.length + 1 ≤ _; omega)
    have lim : c * (x.length+1)^d ≤ 2 ^ width.eval n := by
      have := hwidth n
      have := Nat.lt_two_pow_self (n := width.eval n)
      omega
    apply Classical.choice
    obtain ⟨t,ht,hr⟩ := run a (width.eval n) lim
    obtain ⟨h⟩ := sim x (natBits (out a)) t fits hr
    refine ⟨⟨h.toEvalsTo,h.steps_le_m.trans ?_⟩⟩
    rw [eval_comp,eval_add,eval_X]
    exact TMCompose.eval_mono time (Nat.add_le_add_left (ht.trans bd) n)
  obtain ⟨first⟩ := TMToNats.toNats
  let pre : TM2ComputableInPolyTime inp (encode ∘ natBits ∘ inp) (@id α) :=
    { toTM2ComputableAux := first.toTM2ComputableAux
      time := first.time
      outputsFun := fun a => first.outputsFun (inp a) }
  obtain ⟨mid⟩ := middle
  obtain ⟨post⟩ := TMToBits.toBits
  obtain ⟨both⟩ := TMCompose.comp pre mid
  obtain ⟨last⟩ := TMCompose.comp both post
  refine ⟨{ toTM2ComputableAux := last.toTM2ComputableAux
            time := last.time, outputsFun := ?_ }⟩
  intro a
  simpa only [Function.comp_apply,id_eq,bitsOf_natBits] using last.outputsFun a

end Lax334601Proofs.Simulation
