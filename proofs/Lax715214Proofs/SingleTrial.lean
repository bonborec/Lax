import Lax715214Proofs.WholeEnd

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

theorem Scene.single_trial (s : Scene H S T J bags L j) (d : D ∈ L)
    (m : M ⊆ H.part j) (mw : flat M ⊆ V \ S) (dis : Disjoint D (flat M))
    (r : K ⊆ H.part j) (rs : flat K ⊆ S)
    (cost : k = 1 ∨ k = 2) (sm : M.card ≤ 2) (sr : K.card ≤ 2)
    (z : Legal E K k M) (play : Play E K k (singles D ∪ M) {D ∪ flat M}) :
    Play E K k (singles T ∪ M) {T ∪ flat M} := by
  obtain ⟨a,b⟩ := s.experiments d le_rfl m mw dis r rs cost sm sr z
  obtain ⟨Q,h,_,v⟩ := a.transfer b s d play (by rw [card_singleton]; omega)
  have size := v.bij.card
  rw [card_singleton] at size
  rwa [(h.parts b.initial).one ((comp_conn s.comp).1.mono subset_union_left) size.ge] at h

theorem Scene.no_buffer (s : Scene H S T J bags L j) (d : D ∈ L)
    (r : K ⊆ H.part j) (rs : flat K ⊆ S) (sr : K.card ≤ 2)
    (z : Play E K 1 (singles D) {D}) : Play E K 1 (singles T) {T} := by
  have a : Legal E K 1 ∅ := by
    constructor
    · simp
    intro X _
    simp [redSet]
  simpa [flat] using s.single_trial d (empty_subset _) (by simp [flat]) (by simp [flat])
    r rs (.inl rfl) (by simp) sr a (by simpa [flat] using z)

theorem Scene.one_buffer (s : Scene H S T J bags L j) (d : D ∈ L)
    (a : A ∈ H.part j) (aw : A ⊆ V \ S) (dis : Disjoint D A)
    (b : B ∈ H.part j) (bs : B ⊆ S) (cost : k = 1 ∨ k = 2)
    (z : Play E {B} k (singles D ∪ {A}) {D ∪ A}) :
    Play E {B} k (singles T ∪ {A}) {T ∪ A} := by
  have leg : Legal E {B} k {A} := by
    constructor
    · intro X _
      apply (card_le_card (filter_subset _ _)).trans
      simpa using (card_union_le ({A} : Family) {B})
    intro X _
    have := card_le_card (filter_subset (fun Y => Y ≠ X ∧ Red E X Y) ({A} : Family))
    apply le_trans _ (show 1 ≤ k by omega)
    exact (card_le_card (filter_subset _ _)).trans (card_singleton _).le
  simpa [flat] using s.single_trial d (singleton_subset_iff.mpr a) (by simpa [flat] using aw)
    (by simpa [flat] using dis) (singleton_subset_iff.mpr b) (by simpa [flat] using bs)
    cost (by simp) (by simp) leg (by simpa [flat] using z)

end
end Lax715214Proofs
