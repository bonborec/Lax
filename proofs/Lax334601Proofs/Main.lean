import Lax334601Proofs.Upper
import Lax334601Proofs.Writer

namespace Lax334601Proofs

open Lax334601.ThreePartition Lax334601.CliqueWidth17Hard
open Lax808846.Ram Lax808846.RamComputes
open Lax271696.GraphEncoding

attribute [local irreducible] Reduction.output

theorem encoded (A : Instance) :
    EncodesGraph (Machine.result A) (Reduction.output A).length (Reduction.graph A) :=
  CSR.valid _ (Reduction.adjacent A) (Reduction.adjacent_symm A)
    (Upper.world A).irrefl (Reduction.graph A) (fun _ _ => Iff.rfl)

/-- The vertex count is linear in the length of the unary input. -/
theorem correct_with_size (A : Instance) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
      n ≤ 137 * (44 + 504*(unary A).length) ∧ EncodesGraph (Machine.result A) n G ∧
      ((∃ e : Lax271696.CliqueExpr.Expr n 17, Lax271696.CliqueExpr.ValidFor e G) ↔ Solves A) :=
  ⟨_,Reduction.graph A,Size.output_size A,encoded A,Upper.specification A⟩

theorem correct (A : Instance) : Correct A (Machine.result A) := by
  obtain ⟨n,G,_,enc,spec⟩ := correct_with_size A
  exact ⟨n,G,enc,spec⟩

/--
---
conclusion: Lax334601.CliqueWidth17Hard.reduction
---
For a solution, order the item paths by bins and construct an expression
using eleven base colors and six temporary colors. Conversely, follow a
path through a putative expression. The clock forces each item into one
bin, with enough distinct occupied positions to recover a solution.
The same graph is enumerated from the unary input by bounded RAM loops
that write its compressed sparse rows. The loop proofs give a common
polynomial bound for time, register addresses and stored values.
-/
theorem reduction :
    ∃ (p : Program) (c d : ℕ) (out : Instance → List ℕ), 0 < c ∧
      ∀ A : Instance, Correct A (out A) ∧
        ∀ w : ℕ, c * ((unary A).length + 1)^d ≤ 2^w →
          ComputesInTime w p {unary A} (fun _ => out A)
            (fun x => c * (x.length + 1)^d) := by
  obtain ⟨p,c,d,hc,run⟩ := Machine.polynomial
  exact ⟨p,c,d,Machine.result,hc,fun A => ⟨correct A,run A⟩⟩

end Lax334601Proofs
