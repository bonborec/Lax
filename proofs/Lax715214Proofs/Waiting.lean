import Lax715214Proofs.Quotient

/-! Running two contractions independently when all rectangles
between the final parts are homogeneous. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y A B : Vertices} {P Q R T : Family}

def Clear (E : Edges) (P Q : Family) :=
  ∀ ⦃X⦄, X ∈ P → ∀ ⦃Y⦄, Y ∈ Q → ¬Red E X Y

theorem Clear.symm (h : Clear E P Q) : Clear E Q P :=
  fun _ a _ b r => h b a r.symm

theorem Clear.refine (h : Clear E P Q) (u : Refines R P) (v : Refines T Q) : Clear E R T := by
  intro X x Y y c
  obtain ⟨_,a,l⟩ := u x
  obtain ⟨_,b,k⟩ := v y
  exact h a b (c.mono l k)

theorem Parts.apart (p : Parts V P) (q : Parts W Q) (d : Disjoint V W) :
    Disjoint P Q := by
  apply disjoint_left.mpr
  intro A a b
  obtain ⟨v,hv⟩ := p.ne a
  exact disjoint_left.mp d (p.sub a hv) (q.sub b hv)

theorem Parts.union (p : Parts V P) (q : Parts W Q) (d : Disjoint V W) :
    Parts (V ∪ W) (P ∪ Q) := by
  constructor
  · intro X h
    exact (mem_union.mp h).elim (fun a => p.ne a) (fun a => q.ne a)
  · intro X h
    exact (mem_union.mp h).elim (fun a => (p.sub a).trans subset_union_left)
      (fun a => (q.sub a).trans subset_union_right)
  · intro x h
    rcases mem_union.mp h with a|b
    · obtain ⟨_,t,k⟩ := p.cover a
      exact ⟨_,mem_union_left _ t,k⟩
    obtain ⟨_,t,k⟩ := q.cover b
    exact ⟨_,mem_union_right _ t,k⟩
  intro X Y x y v s t
  rcases mem_union.mp x with a|a <;> rcases mem_union.mp y with b|b
  · exact p.unique a b s t
  · exact (disjoint_left.mp d (p.sub a s) (q.sub b t)).elim
  · exact (disjoint_left.mp d (p.sub b t) (q.sub a s)).elim
  exact q.unique a b s t

theorem Width.union (u : Width E P) (v : Width E Q) (c : Clear E P Q) :
    Width E (P ∪ Q) := by
  intro X x
  rcases mem_union.mp x with a|a
  · apply le_trans _ (u a)
    apply card_le_card
    intro Y y
    obtain ⟨b,n,r⟩ := mem_redSet.mp y
    exact mem_redSet.mpr ⟨(mem_union.mp b).resolve_right (fun k => c a k r),n,r⟩
  apply le_trans _ (v a)
  apply card_le_card
  intro Y y
  obtain ⟨b,n,r⟩ := mem_redSet.mp y
  exact mem_redSet.mpr ⟨(mem_union.mp b).resolve_left (fun k => c k a r.symm),n,r⟩

theorem Join.union (j : Join P R) (d : Disjoint P Q) : Join (P ∪ Q) (R ∪ Q) := by
  obtain ⟨A,a,B,b,n,rfl⟩ := j
  refine ⟨A,mem_union_left _ a,B,mem_union_left _ b,n,?_⟩
  ext X
  simp only [mem_union,mem_merge]
  have z (x : X ∈ Q) : X ≠ A ∧ X ≠ B :=
    ⟨fun e => disjoint_left.mp d a (e ▸ x),fun e => disjoint_left.mp d b (e ▸ x)⟩
  tauto

theorem Reach.wait (p : Parts V P) (q : Parts W Q) (d : Disjoint V W)
    (z : Reach E P R) (w : Width E Q) (c : Clear E R Q) :
    Reach E (P ∪ Q) (R ∪ Q) := by
  induction z with
  | start a => exact .start (a.union w c)
  | snoc z j a ih =>
    exact (ih (c.refine j.refines (.refl _))).snoc
      (j.union ((z.parts p).apart q d)) (a.union w c)

theorem Reach.parallel (p : Parts V P) (q : Parts W Q) (d : Disjoint V W)
    (z : Reach E P R) (w : Reach E Q T) (c : Clear E R T) :
    Reach E (P ∪ Q) (R ∪ T) := by
  apply (z.wait p q d w.first (c.refine (.refl _) w.refines)).trans
  rw [union_comm R Q,union_comm R T]
  exact w.wait q (z.parts p) d.symm z.last c.symm

theorem singles_union (V W : Vertices) : singles (V ∪ W) = singles V ∪ singles W :=
  image_union _ _

theorem wait_singles (z : Reach E (singles V) P) (d : Disjoint V W)
    (h : ∀ X ∈ P, ∀ w ∈ W, ¬ Red E X {w}) :
    Reach E (singles (V ∪ W)) (P ∪ singles W) := by
  rw [singles_union]
  apply z.wait (singles_parts _) (singles_parts _) d (width_singles _ _)
  intro X x Y y
  obtain ⟨w,m,rfl⟩ := mem_image.mp y
  exact h _ x w m

end
end Lax715214Proofs
