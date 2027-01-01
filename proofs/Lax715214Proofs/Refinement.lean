import Lax715214Proofs.Layout

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {V X Y T U D : Vertices} {P Q R : Family} {f : ℕ}

theorem Refines.card (h : Refines P Q) (p : Parts V P) (q : Parts V Q) : Q.card ≤ P.card := by
  apply card_le_card_of_surjOn (piece Q)
  intro T t
  obtain ⟨x,xt⟩ := q.ne t
  obtain ⟨U,u,xu⟩ := p.cover (q.sub t xt)
  exact ⟨U,u,q.piece_eq t (p.ne u) (h.to q u t xu xt)⟩

theorem Refines.same_or_join (h : Refines P Q) (p : Parts V P) (q : Parts V Q) :
    P = Q ∨ ∃ R, Join P R ∧ Refines R Q := by
  by_cases same : ∀ T ∈ P, T ∈ Q
  · left
    exact eq_of_subset_of_card_le (fun _ m => same _ m) (h.card p q)
  push Not at same
  obtain ⟨T,t,nt⟩ := same
  obtain ⟨D,d,td⟩ := h t
  obtain ⟨x,xd,nx⟩ := not_subset.mp (show ¬D ⊆ T from fun l => nt (Subset.antisymm l td ▸ d))
  obtain ⟨U,u,xu⟩ := p.cover (q.sub d xd)
  have ne : T ≠ U := fun e => nx (e.symm ▸ xu)
  refine .inr ⟨_,⟨T,t,U,u,ne,rfl⟩,?_⟩
  intro B b
  rcases mem_merge.mp b with rfl|⟨m,_⟩
  · exact ⟨_,d,union_subset td (h.to q u d xu xd)⟩
  exact h m

theorem Refines.strict (h : Refines P Q) (p : Parts V P) (q : Parts V Q) (ne : P ≠ Q) :
    Q.card < P.card := by
  obtain ⟨R,j,r⟩ := (h.same_or_join p q).resolve_left ne
  have := r.card (p.join j) q
  have := j.card p
  omega

theorem Refines.equal (h : Refines P Q) (p : Parts V P) (q : Parts V Q) (l : P.card ≤ Q.card) :
    P = Q := by_contra fun ne => (h.strict p q ne).not_ge l

theorem Refines.move (h : Refines P Q) (p : Parts V P) (q : Parts V Q)
    (l : P.card ≤ Q.card + 1) : Move P Q := by
  rcases h.same_or_join p q with eq|⟨R,j,r⟩
  · exact .inl eq
  have := j.card p
  exact .inr (r.equal (p.join j) q (by omega) ▸ j)

/-- Cost of one projected step. A zero flag forces a stutter. -/
def Advance (P Q : Family) (f : ℕ) := Refines P Q ∧ P.card ≤ Q.card + f

theorem Advance.refl (P : Family) (f : ℕ) : Advance P P f :=
  ⟨.refl _,Nat.le_add_right _ _⟩

theorem Advance.move (a : Advance P Q f) (p : Parts V P) (q : Parts V Q) (l : f ≤ 1) :
    Move P Q := a.1.move p q (a.2.trans (Nat.add_le_add_left l _))

theorem Move.advance (m : Move P Q) (p : Parts V P) : Advance P Q 1 := by
  refine ⟨m.refines,?_⟩
  rcases m with rfl|j
  · exact Nat.le_succ _
  exact (j.card p).ge

theorem Refines.far (h : Refines P Q) (p : Parts V P) (q : Parts V Q) (X : Vertices) :
    flat (Lax715214Proofs.far Q X) ⊆ flat (Lax715214Proofs.far P X) := by
  intro x hx
  obtain ⟨T,ht,xt⟩ := mem_flat.mp hx
  obtain ⟨t,d⟩ := mem_far.mp ht
  obtain ⟨U,u,xu⟩ := p.cover (q.sub t xt)
  exact mem_flat.mpr ⟨U,mem_far.mpr ⟨u,d.mono_left (h.to q u t xu xt)⟩,xu⟩

theorem Parts.card_near (p : Parts V P) (X : Vertices) :
    (near P X).card = (restrict P X).card := by
  have eq : restrict P X = (near P X).image (· ∩ X) := by
    ext K
    rw [mem_image]
    exact ⟨key_near,by rintro ⟨T,t,rfl⟩;exact near_key t⟩
  rw [eq]
  exact (card_image_of_injOn (fun _ t _ u => (p.key_inj t u).mp)).symm

theorem Parts.card_far (p : Parts V P) (X : Vertices) :
    (far P X).card + (restrict P X).card = P.card := by
  rw [← p.card_near]
  have eq : far P X ∪ near P X = P :=
    Subset.antisymm (union_subset (far_subset _ _) (near_subset _ _))
      fun _ h => mem_union.mpr (near_or_far h X).symm
  exact (card_union_of_disjoint (disjoint_left.mpr fun _ f n => near_not_far n f)).symm.trans
    (congrArg card eq)

end
end Lax715214Proofs
