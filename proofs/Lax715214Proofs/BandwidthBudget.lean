import Mathlib.Data.Nat.Dist

namespace Lax715214Proofs.BandwidthBudget

def threshold : ℕ := 16_383
def trackDegree : ℕ := 13

def clauseCost (size : ℕ) : ℕ := if size = 0 then 0 else 2 * size - 1

def privatePads (before after size : ℕ) : ℕ :=
  threshold - (before + 2 * after + clauseCost size)

/-- All track layers, including the blank first and last layers,
give sufficiently large and sufficiently balanced private pads. -/
theorem pad_bounds {before after size : ℕ} (hb : before ≤ trackDegree)
    (ha : after ≤ trackDegree) (hs : size ≤ 3) :
    8169 ≤ privatePads before after size / 2 ∧
    (privatePads before after size + 1) / 2 ≤ 8192 := by
  unfold privatePads threshold trackDegree clauseCost at *
  split <;> omega

/-- Each signal has at least this many pad and neighboring positions.
The first layer uses a shared pad of 26 vertices per pair. -/
theorem signal_support {before after size pad : ℕ}
    (hs : size ≤ 3)
    (hb : before = trackDegree ∨ (before = 0 ∧ size = 0))
    (hpad : privatePads before after size / 2 ≤ pad) :
    8195 ≤ pad + (if before = 0 then 26 else 0) + before + after := by
  unfold privatePads threshold trackDegree clauseCost at *
  rcases hb with rfl | ⟨rfl, rfl⟩ <;> split at hpad <;> simp_all <;> omega

end Lax715214Proofs.BandwidthBudget
