import Lax715214Proofs.Stationary

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {J X Y D S : Vertices} {P R M : Family}
    {k : ℕ} {g : Vertices → Vertices} {c : Seed}

namespace Wired

variable (h : Wired E S D J M R k g c)
include h

theorem charge (x : X ∈ R.image g) :
    (redSet (trial E D c) (fixed R g) X).card + k = 2 := by
  have eq : redSet (trial E D c) (fixed R g) X = if k = 1 then {g ∅} else ∅ := by
    ext Y
    rw [mem_redSet]
    by_cases v : Y = g ∅
    · subst Y
      have n : g ∅ ≠ X := fun e => h.ghost_ne (e.symm ▸ x)
      by_cases a : k = 1 <;> simp [fixed,n,h.ghost_red x,a]
    have no : Y ∉ redSet (trial E D c) (fixed R g) X := by
      intro m
      obtain ⟨z,n,r⟩ := mem_redSet.mp m
      exact h.pin_clear x ((mem_insert.mp z).resolve_left v) n r
    rw [← mem_redSet]
    split <;> simp [no,v]
  rw [eq]
  rcases h.exp.cost with e|e <;> simp [e]

theorem width_fixed : Width (trial E D c) (fixed R g) := by
  intro X x
  rcases mem_insert.mp x with rfl|u
  · apply le_trans _ (card_image_le.trans h.exp.maxR : (R.image g).card ≤ 2)
    apply card_le_card
    intro Y y
    obtain ⟨v,n,_⟩ := mem_redSet.mp y
    exact (mem_insert.mp v).resolve_left n
  have := h.charge u
  omega

theorem uncharge (p : Parts (mobileSet D M g) P) (w : Width (trial E D c) (P ∪ fixed R g)) :
    Legal (trial E D c) (R.image g) k P := by
  constructor
  · intro X x
    apply le_trans _ (w (mem_union_left _ x))
    exact card_le_card (filter_subset_filter _ (union_subset_union (Subset.refl _) (subset_insert _ _)))
  intro X x
  have a := w (mem_union_right P (mem_insert_of_mem x : X ∈ fixed R g))
  rw [red_union_card (p.apart h.fixedParts h.fixedDis)] at a
  have := h.charge x
  omega

theorem charge_play (z : Play (trial E D c) (R.image g) k (singles D ∪ M.image g) P) :
    Reach (trial E D c) (startAt D c) (P ∪ fixed R g) := by
  rw [h.start]
  apply z.restore h.mobileParts h.fixedParts h.fixedDis h.width_fixed
    (fun _ x => (h.charge x).le)
  intro X x n Y y r
  obtain rfl := (mem_insert.mp x).resolve_right n
  exact h.ghost_clear ((z.parts h.mobileParts).sub y) (red_iff.mp r.symm).2

theorem encode_play (z : Play E R k (singles D ∪ M) P) :
    Reach (trial E D c) (startAt D c)
      (exchange (singles D ∪ M) (recode M g) P ∪ fixed R g) :=
  h.charge_play (h.encode.compare.play h.exp.initial h.mobileParts
    (fun _ r => (h.exp.pins _ r).2.2.1) z)

end Wired
end
end Lax715214Proofs
