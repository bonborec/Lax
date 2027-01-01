import Lax715214Proofs.PairHome

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

theorem spare_budget (w : Width E P) (u : U ∈ P) (a : A ∈ redSet E P U)
    (m : A ∈ M) (cost : k = 1 ∨ k = 2) (high : k = 2 → Only E P U A) :
    (redSet E (P \ M) U).card + k ≤ 2 := by
  have sub : redSet E (P \ M) U ⊆ (redSet E P U).erase A := by
    intro Z z
    obtain ⟨v,n,r⟩ := mem_redSet.mp z
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp v).2 (e.symm ▸ m),
      mem_redSet.mpr ⟨(mem_sdiff.mp v).1,n,r⟩⟩
  have size := card_le_card sub
  rw [card_erase_of_mem a] at size
  have b := w u
  rcases cost with rfl|rfl
  · omega
  have l : redSet E P U ⊆ {A} := fun _ h => mem_singleton.mpr (high rfl h)
  have := card_le_card l
  rw [card_singleton] at this
  omega

theorem pair_insertion : PairInsertion := by
  intro E V S T J D X Y R A B U bags L H i j s d h
  let k := if Only E (H.part j) U A then 2 else 1
  have cost : k = 1 ∨ k = 2 := by unfold k; split <;> simp
  obtain ⟨Q,g,run,b,homes⟩ := h.home s d cost (by simp [k])
  have p := H.parts j
  have w := H.width j
  apply resume_play p s.apart w h.stop.pair s.wait s.tail run b (fun _ m => (homes _ m).1)
    _ (pair_red (mem_redSet.mp h.stop.edge).2.2)
  · intro Z z
    obtain rfl := mem_singleton.mp z
    exact spare_budget w h.stop.station h.stop.pinned (by simp) cost (by simp [k])
  · intro Z z n C c r
    obtain ⟨a,l⟩ := mem_sdiff.mp z
    simp at l n c
    have mem := mem_redSet.mpr ⟨a,show Z ≠ C from by rcases c with rfl|rfl; exact l.1; exact l.2,
      r.symm⟩
    rcases c with rfl|rfl
    · exact (w.two h.stop.left h.stop.edge h.stop.pin h.stop.ys mem).elim l.2 n
    exact l.1 (h.only mem)
  intro C c Z z
  have pm := p.of_sub h.stop.pair
  have q := run.parts ((singles_parts T).union pm
    (s.apart.symm.mono_right (flat_sub p h.stop.pair)))
  have sub : g C ⊆ C ∪ (g C ∩ T) := by
    intro v a
    rcases mem_union.mp (q.sub (b.mem c) a) with t|t
    · exact mem_union_right _ (mem_inter.mpr ⟨a,t⟩)
    obtain ⟨G,m,u⟩ := pm.cover t
    have eq := q.unique (b.mem m) (b.mem c) ((homes _ m).1 u) a
    exact mem_union_left _ (b.inj m c eq ▸ u)
  apply (color_mono E (Subset.refl _) sub).trans
  rw [color_union_right]
  apply union_subset (Subset.refl _)
  apply s.paint (mem_sdiff.mp z).1 (h.stop.pair c) _ inter_subset_right (homes _ c).2
  simp at c
  rcases c with rfl|rfl
  · exact h.stop.bx
  exact h.stop.by'

end
end Lax715214Proofs
