import Lax715214Proofs.BandGraph
import Mathlib.Logic.Equiv.Fin.Basic

namespace Lax715214Proofs.Band

open Finset
open scoped Classical

variable {N : ℕ} (n : ℕ)

/-- Sort the rails by physical position, breaking a tie in favor of track A. -/
def railKey (r : Rail N) : ℕ := 2 * place n r + r.2.toNat

theorem railKey_inj : Function.Injective (railKey (N := N) n) := by
  rintro ⟨a,_|_⟩ ⟨b,_|_⟩ h <;>
    simp [railKey,place,trackA,trackB,Fin.ext_iff] at h ⊢ <;> omega

def earlier (r : Rail N) := univ.filter (fun s : Rail N => railKey n s < railKey n r)
def rank (r : Rail N) := (earlier n r).card

@[simp] theorem mem_earlier {a b : Rail N} : a ∈ earlier n b ↔ railKey n a < railKey n b :=
  by simp [earlier]

theorem rail_count (N : ℕ) : Fintype.card (Rail N) = 2*N := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.mul_comm]

theorem rank_lt (r : Rail N) : rank n r < 2*N := by
  rw [← rail_count,← card_univ]
  apply card_lt_card
  exact ⟨subset_univ _,fun h => lt_irrefl _ ((mem_earlier _).mp (h (mem_univ r)))⟩

theorem rank_mono {a b : Rail N} (h : railKey n a ≤ railKey n b) : earlier n a ⊆ earlier n b :=
  fun _ m => (mem_earlier _).mpr (lt_of_lt_of_le ((mem_earlier _).mp m) h)

theorem rank_strict {a b : Rail N} (h : railKey n a < railKey n b) : rank n a < rank n b := by
  apply card_lt_card
  exact ⟨rank_mono _ h.le,fun s => lt_irrefl _ ((mem_earlier _).mp (s ((mem_earlier _).mpr h)))⟩

theorem rank_inj : Function.Injective (rank (N := N) n) := by
  intro r s e
  apply railKey_inj n
  exact le_antisymm (le_of_not_gt fun h => (rank_strict _ h).ne e.symm)
    (le_of_not_gt fun h => (rank_strict _ h).ne e)

noncomputable def rankEquiv : Rail N ≃ Fin (2*N) :=
  Equiv.ofBijective (fun r => ⟨rank n r,rank_lt n r⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => rank_inj n (congrArg Fin.val h),by rw [rail_count,Fintype.card_fin]⟩)

theorem rank_le (a b : Rail N) :
    rank n a ≤ rank n b + (railKey n a - railKey n b) := by
  rcases le_total (railKey n a) (railKey n b) with h|h
  · exact (card_le_card (rank_mono _ h)).trans (Nat.le_add_right ..)
  have size : (earlier n a \ earlier n b).card ≤ (Ico (railKey n b) (railKey n a)).card := by
    refine card_le_card_of_injOn (railKey n) ?_ (railKey_inj n).injOn
    intro x m
    simp only [mem_coe,mem_sdiff,mem_earlier,not_lt,mem_Ico] at m ⊢
    exact m.symm
  rw [Nat.card_Ico] at size
  have := card_sdiff_add_card_eq_card (rank_mono n h)
  unfold rank
  omega

theorem rank_dist {a b : Rail N} (h : Nat.dist (place n a) (place n b) ≤ 2) :
    Nat.dist (rank n a) (rank n b) ≤ 5 := by
  have x := rank_le n a b
  have y := rank_le n b a
  unfold railKey at x y
  have := Bool.toNat_le a.2
  have := Bool.toNat_le b.2
  unfold Nat.dist at *
  omega

end Lax715214Proofs.Band
