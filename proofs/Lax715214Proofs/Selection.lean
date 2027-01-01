import Lax715214Proofs.ProfileBound

/-! Locating a repeated type using only trials on branches of a
minimum family. The ten reserved vertices suffice for five pairs. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def reserve (n : ℕ) := (range 10).image (fun i => n + i)

theorem reserve_card (n : ℕ) : (reserve n).card = 10 := by
  unfold reserve
  rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),card_range]

theorem reserve_disj {V : Vertices} {n : ℕ} (h : V ⊆ range n) : Disjoint V (reserve n) := by
  apply disjoint_left.mpr
  intro x a b
  obtain ⟨i,_,rfl⟩ := mem_image.mp b
  exact (Nat.not_lt_of_le (Nat.le_add_right n i)) (mem_range.mp (h a))

def threshold (bags : Family) :=
  1000000 * profileBound (cap bags) 10 + cap bags + 1

theorem threshold_high (bags : Family) : cap bags < threshold bags := by
  unfold threshold; omega

def peers (E : Edges) (V J : Vertices) (bags : Family) (u : Vertices × ℕ) (D : Vertices) :=
  (branches E V u.1 u.2).filter fun X => profile E u.1 J X bags = profile E u.1 J D bags

def repeated (E : Edges) (V J : Vertices) (bags : Family) (u : Vertices × ℕ) :=
  (branches E V u.1 u.2).filter fun D => 1000000 < (peers E V J bags u D).card

def candidates (E : Edges) (V J : Vertices) (bags : Family) :=
  (best E V bags (threshold bags)).biUnion (repeated E V J bags)

variable {E : Edges} {V J D : Vertices} {bags : Family} {u : Vertices × ℕ}

theorem repeated_exists (h : u ∈ best E V bags (threshold bags)) (k : J.card ≤ 10) :
    (repeated E V J bags u).Nonempty := by
  have large := (mem_options.mp (mem_filter.mp h).1).2.2
  unfold threshold at large
  by_contra no
  have le : (branches E V u.1 u.2).card ≤ 1000000 * (profilePool u.1 J).card := by
    apply card_le_mul_card_image_of_maps_to
      (f := fun X => profile E u.1 J X bags) (fun _ _ => profile_mem _ _ _ _ _)
    intro b _
    by_contra! a
    obtain ⟨D,m⟩ := card_pos.mp (lt_trans (by decide : 0 < 1000000) a)
    obtain ⟨d,rfl⟩ := mem_filter.mp m
    exact no ⟨D,mem_filter.mpr ⟨d,a⟩⟩
  have := le.trans (Nat.mul_le_mul_left _ (profilePool_le (best_card h) k))
  omega

theorem candidates_stop (k : J.card ≤ 10) (none : ¬(candidates E V J bags).Nonempty)
    (hit : Hits E V bags) : Few E V bags (compBound bags (threshold bags)) := by
  apply few_stop hit (threshold_high _)
  rintro ⟨u,h⟩
  obtain ⟨D,d⟩ := repeated_exists h k
  exact none ⟨D,mem_biUnion.mpr ⟨u,h,d⟩⟩

theorem candidates_spec (d : D ∈ candidates E V J bags) :
    ∃ (S : Vertices) (B : Family), D ∈ comps E (V \ S) ∧ nbhd E V D = S ∧ D ∉ B ∧ 1000000 ≤ B.card ∧
      ∀ X ∈ B, X ∈ comps E (V \ S) ∧ nbhd E V X = S ∧
        profile E S J X bags = profile E S J D bags := by
  obtain ⟨u,_,r⟩ := mem_biUnion.mp d
  obtain ⟨m,l⟩ := mem_filter.mp r
  obtain ⟨x,y,_⟩ := mem_branches.mp m
  have z : D ∈ peers E V J bags u D := mem_filter.mpr ⟨m,rfl⟩
  refine ⟨u.1,(peers E V J bags u D).erase D,x,y,notMem_erase _ _,?_,?_⟩
  · rw [card_erase_of_mem z]; omega
  intro X hx
  obtain ⟨a,b⟩ := mem_filter.mp (mem_of_mem_erase hx)
  obtain ⟨v,w,_⟩ := mem_branches.mp a
  exact ⟨v,w,b⟩

end
end Lax715214Proofs
