import Lax715214Proofs.BandNumbers
import Lax715214Proofs.BandNP
import Lax715214Proofs.BandSource

namespace Lax715214Proofs.Band

open Lax715214.BandwidthHardness Lax228581.TwinWidth Lax429075.Satisfiability
open Lax528502Proofs Lax434930.PolynomialTime
open Lax528502.ColoringInstances (binary)
open scoped Classical

/-- Number the vertices by their positions in any supplied layout.
This preserves twin-width for every threshold. -/
theorem ordered_width {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (G : SimpleGraph V)
    (π : Fin n ≃ V) (d : ℕ) :
    HasTwinWidthAtMost (G.comap π) d ↔ HasTwinWidthAtMost G d := by
  constructor
  · refine relabel π.symm ?_
    intro x y
    simp
  · exact relabel π (fun _ _ => Iff.rfl)

theorem encoded_iff {n : ℕ} (G : SimpleGraph (Fin n)) (h : LayoutHasBandwidthAtMost G 600000000) :
    binary (Lax528502.ContractionInput.graph (Equiv.refl _) G) ∈ recognition ↔
      HasTwinWidthAtMost G 16383 := by
  constructor
  · rintro ⟨m,H,e,_,t⟩
    have eq := congrArg BitParsing.parse e
    rw [BitParsing.parse_binary,BitParsing.parse_binary,Option.some.injEq,
      Lax528502.ContractionInput.graph,Lax528502.ContractionInput.graph,List.cons.injEq] at eq
    obtain ⟨rfl,eq⟩ := eq
    have same : G = H := by
      apply SimpleGraph.ext
      funext i j
      apply propext
      have read := congrArg (fun M : List ℕ => M.getD (i.val*n+j.val) 0) eq
      change (Lax528502.ContractionInput.matrix _ _ G.Adj).getD _ 0 =
        (Lax528502.ContractionInput.matrix _ _ H.Adj).getD _ 0 at read
      rw [MatrixRead.matrix_get,MatrixRead.matrix_get] at read
      split_ifs at read <;> grind
    rwa [same]
  · exact fun t => ⟨_,G,rfl,h,t⟩

noncomputable def instanceGraph (ts : List SatMarks.Tag) := ordered (board ts).spec

noncomputable def output (ts : List SatMarks.Tag) :=
  Lax528502.ContractionInput.graph (Equiv.refl _) (instanceGraph ts)

noncomputable def reduction (w : Word) : Word := binary (output (SatMarks.parse w))

theorem reduction_correct (w : Word) :
    w ∈ SAT ↔ HasTwinWidthAtMost (instanceGraph (SatMarks.parse w)) 16383 := by
  rw [instanceGraph,ordered,ordered_width,source_iff]

end Lax715214Proofs.Band
