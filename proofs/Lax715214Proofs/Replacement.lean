import Lax715214Proofs.Profile

/-! Semantics of equality of types. This is the only use of the cut
dynamic program in the proof of the deletion rule. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}
variable {S D' J : Vertices} {bags : Family} {F G : Edges}
variable {c : Seed}

/-- Correspondence of the outputs of a trial on two different branches. -/
structure Matched (E : Edges) (S D T : Vertices) (c : Seed) (P Q : Family)
    (b : Vertices → Vertices) : Prop where
  bij : Bij P Q b
  aux : ∀ ⦃X⦄, X ∈ P → X ∩ c.1 = b X ∩ c.1
  data : ∀ ⦃X⦄, X ∈ P → ((X ∩ D).Nonempty ↔ (b X ∩ T).Nonempty)
  row : ∀ ⦃X⦄, X ∈ P → ∀ ⦃s⦄, s ∈ S → color E (X ∩ D) {s} = color E (b X ∩ T) {s}
  col : ∀ ⦃X⦄, X ∈ P → ∀ ⦃Y⦄, Y ∈ P →
    color (trial E D c) X Y = color (trial E T c) (b X) (b Y)

theorem matched_of_marks {b : Vertices → Vertices} (bij : Bij P Q b)
    (z : ∀ X ∈ P, labels (marks E S D c.1) X = labels (marks E S T c.1) (b X))
    (col : ∀ X ∈ P, ∀ Y ∈ P, color (trial E D c) X Y = color (trial E T c) (b X) (b Y)) :
    Matched E S D T c P Q b := by
  refine ⟨bij,?_,?_,?_,fun X h Y k => col X h Y k⟩
  · intro X h
    ext x
    simp only [mem_inter]
    by_cases a : x ∈ c.1
    · simp only [← marks_aux (E := E) (D := D) (S := S) (X := X) a,
        z X h,marks_aux a]
    simp [a]
  · intro X h
    exact (marks_data (E := E) (S := S) (J := c.1)).symm.trans (by rw [z X h,marks_data])
  intro X h s a
  ext i
  by_cases k : i ≤ 1
  · exact (marks_row (E := E) (J := c.1) k a).symm.trans (by rw [z X h,marks_row k a])
  have no (X : Vertices) : i ∉ color E X {s} := by
    intro m
    obtain ⟨u,_,v,_,rfl⟩ := mem_color.mp m
    exact k (ink_le_one _ _ _)
  simp [no]

theorem replacement (eq : profile E S J D bags = profile E S J T bags)
    (hit : Hits E D bags) (ne : D.Nonempty) (dj : Disjoint D J) (seed : c ∈ seeds S J)
    (init : Reach (trial E D c) (singles (D ∪ c.1)) (startAt D c))
    (dst : Parts (T ∪ c.1) (startAt T c))
    (z : Reach (trial E D c) (startAt D c) Q) (le : Q.card ≤ 4) :
    ∃ R, Reach (trial E T c) (startAt T c) R ∧ ∃ b, Matched E S D T c Q R b := by
  obtain ⟨f,u,A,_,vis,r⟩ := solve_complete ((trial_core dj seed).hit hit) subset_union_left
    (ne.mono subset_union_left) init z le (marks E S D c.1)
  have p := (init.trans z).parts (singles_parts _)
  obtain ⟨d,m⟩ := stamps_nonempty ((r.card_eq p vis).trans_le le)
  have a : (c,d) ∈ (profile E S J D bags).2 :=
    profile_iff.mpr ⟨seed,mem_filter.mpr ⟨mem_biUnion.mpr ⟨_,u,m⟩,
      stamp_in_pool p vis r le m (marks_sub _ _ _ _ _)⟩⟩
  rw [eq] at a
  obtain ⟨g,v,w⟩ := mem_biUnion.mp (mem_filter.mp (profile_iff.mp a).2).1
  obtain ⟨R,l,_,B,_,seen,o⟩ := solve_sound dst subset_union_left v
  obtain ⟨i,s⟩ := r.shows p vis m
  obtain ⟨j,t⟩ := o.shows (l.parts dst) seen w
  obtain ⟨b,bij,tag,col⟩ := s.compare t
  exact ⟨_,l,_,matched_of_marks bij tag col⟩

end
end Lax715214Proofs
