import Lax715214Proofs.CanSolve

/-! Recognition with a bound on the number of components outside
the union of any four bags. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}
variable {bags : Family}

theorem accept_empty (E : Edges) : Accept E ∅ :=
  ⟨_,.start (width_singles _ _),by simp [singles]⟩

theorem Inside.card_eq (p : Parts V Q) (vis : far Q A = ∅) (h : Inside E L V V A Q f) :
    f.keys.card = Q.card := by
  rw [h.keys,← p.card_far A,vis,card_empty,zero_add]

theorem accept_sparse (hit : Hits E V bags) :
    Accept E V ↔ V = ∅ ∨ ∃ f ∈ solve E ∅ V V bags (singles V), f.keys.card ≤ 1 := by
  constructor
  · rintro ⟨Q,z,l⟩
    rcases V.eq_empty_or_nonempty with h|h
    · exact .inl h
    obtain ⟨f,m,A,_,vis,r⟩ := solve_complete hit (Subset.refl _) h
      (.start (width_singles E V)) z (l.trans (by decide)) ∅
    exact .inr ⟨_,m,(r.card_eq (z.parts (singles_parts V)) vis).trans_le l⟩
  rintro (rfl|⟨f,m,l⟩)
  · exact accept_empty E
  obtain ⟨Q,z,_,A,_,vis,r⟩ := solve_sound (singles_parts _) (Subset.refl _) m
  exact ⟨Q,z,(r.card_eq (z.parts (singles_parts _)) vis).symm.trans_le l⟩

variable {I : Type} {C : Context I} {e : I → Edges} {v : I → Vertices}
    {q : I → Family} {n : I → ℕ}

theorem Can.sparse (ce : Can C e) (cv : Can C v) (cf : Can C q)
    (kb : Small C (fun i => Lax715214Proofs.cap (q i))) (kn : Small C n)
    (few : ∀ i, Few (e i) (v i) (q i) (n i)) (hit : ∀ i, Hits (e i) (v i) (q i)) :
    Can C (fun i => Accept (e i) (v i)) := by
  have work := ce.solveCalc (.empty _) cv cv cf cv.singles
    ((Small.lit C 0).of_le (by simp)) ((Small.lit C 0).of_le (by simp [labels]))
    kb kn few (fun _ => Subset.refl _)
  have f : Can C (fun i => v i = ∅ ∨ ∃ t ∈ solve (e i) ∅ (v i) (v i) (q i) (Lax715214Proofs.singles (v i)),
      t.keys.card ≤ 1) := by fpt [Can.getKeys]
  exact f.iff fun i => (accept_sparse (hit i)).symm

end
end Lax715214Proofs
