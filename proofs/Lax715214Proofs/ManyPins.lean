import Lax715214Proofs.PairInsert

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

theorem Calm.slice (c : Calm E S D Q) (b : B ∈ Q) {v : ℕ} (a : v ∈ B) (s : v ∈ S)
    (u : X ⊆ D) : color E X B = color E X {v} := by
  apply Calm.rows (S := S) _ b a s
  intro Y y t m w
  exact ⟨(c y m w).1,fun _ l => (c y m w).2 _ (u l)⟩

theorem many_pins (p : Parts V P) (q : Parts V Q) (ref : Refines P Q)
    (w : Width E P) (d : D ⊆ V \ S) (c : Calm E S D Q)
    (pins : M ⊆ Q) (ps : flat M ⊆ S)
    (budget : ∀ B ∈ M, ∀ v ∈ B, (near (redSet E P (block P v)) D).card ≤ k) :
    Legal E M k (restrict P D) := by
  have rep {B} (b : B ∈ M) {v} (m : v ∈ B) :
      block P v ∈ P ∧ block P v ⊆ B ∧ Disjoint (block P v) D := by
    have vv := q.sub (pins b) m
    have l := ref.block p q vv
    rw [q.block_eq (pins b) m] at l
    exact ⟨p.has vv,l,disjoint_sdiff_self_right.mono
      ((l.trans ((q.of_sub pins).sub b)).trans ps) d⟩
  have shrink {B} (b : B ∈ M) {v} (m : v ∈ B) {X} (x : X ⊆ D) (r : Red E X B) :
      Red E X (block P v) := by
    unfold Red at r
    rw [c.slice (pins b) m (ps ((q.of_sub pins).sub b m)) x] at r
    exact Red.mono r (Subset.refl _) (singleton_subset_iff.mpr (p.mem (q.sub (pins b) m)))
  constructor
  · intro X x
    obtain ⟨ne,Y,y,rfl⟩ := mem_restrict.mp x
    apply le_trans _ (w y)
    apply card_le_card_of_surjOn (fun Z => if (Z ∩ D).Nonempty then Z ∩ D
      else if h : Z.Nonempty then block Q (Z.min' h) else ∅)
    intro Z z
    obtain ⟨u,n,r⟩ := mem_redSet.mp z
    rcases mem_union.mp u with m|m
    · obtain ⟨a,G,g,rfl⟩ := mem_restrict.mp m
      exact ⟨G,mem_redSet.mpr ⟨g,fun e => n (by rw [e]),
        r.mono inter_subset_left inter_subset_left⟩,if_pos a⟩
    obtain ⟨v,a⟩ := q.ne (pins m)
    obtain ⟨l,h,o⟩ := rep m a
    have skip := mt not_disjoint_iff_nonempty_inter.mpr (not_not.mpr o)
    refine ⟨_,mem_redSet.mpr ⟨l,fun e => skip (e.symm ▸ ne),
      (shrink m a inter_subset_right r).mono inter_subset_left (Subset.refl _)⟩,?_⟩
    simp only [if_neg skip,dif_pos (p.ne l)]
    exact q.block_eq (pins m) (h (min'_mem _ _))
  intro B b
  obtain ⟨v,m⟩ := q.ne (pins b)
  obtain ⟨l,_,o⟩ := rep b m
  apply le_trans _ (budget _ b _ m)
  apply le_trans _ (pin_bound l (Subset.refl _) o)
  apply card_le_card
  intro X x
  obtain ⟨a,_,r⟩ := mem_redSet.mp x
  have sub := (p.project (d.trans sdiff_subset)).sub a
  obtain ⟨_,u⟩ := (p.project (d.trans sdiff_subset)).ne a
  exact mem_redSet.mpr ⟨a,fun e => disjoint_right.mp o (sub u) (e ▸ u),
    (shrink b m sub r.symm).symm⟩

end
end Lax715214Proofs
