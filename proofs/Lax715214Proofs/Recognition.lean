import Lax715214Proofs.BulkInsert

namespace Lax715214Proofs
open Lax715214.Recognition Lax228581.Treewidth Lax228581.TwinWidth Lax808846.Ram

/--
---
conclusion: Lax715214.Recognition.recognition_fpt
---
-/
theorem recognition_fpt :
    ∃ (p : Program) (f : ℕ → ℕ) (c : ℕ), Computable f ∧
      ∀ (n m k : ℕ) (G : SimpleGraph (Fin n)) (D : TreeDecomposition G)
        (order : Fin m ≃ D.Node),
        m ≤ n + 1 → (∀ i, (D.bag i).card ≤ k + 1) →
        let x := input G D order
        let bound := f k * (n + 1) ^ c
        ∀ W : ℕ, bound + x.length + 1 < 2 ^ W →
          ∃ (t b : ℕ), t ≤ bound ∧ RunsTo W p x [b] t ∧
            b ≤ 1 ∧ (b = 1 ↔ HasTwinWidthAtMost G 2) :=
  Instance.compile (Instance.algorithm (insertion_of_sites simple_insertion pair_insertion bulk_insertion))

end Lax715214Proofs
