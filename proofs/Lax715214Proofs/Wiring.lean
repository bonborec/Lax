import Lax715214Proofs.Palette

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V J X Y Z U A B M D T : Vertices} {P Q L K R S : Family}
    {a b : Vertices → ℕ} {x y : ℕ} {q : Paint}

theorem Refines.realize (p : Parts V P) (t : Parts V Q) (r : Refines P Q)
    (w : ∀ R, Parts V R → Refines P R → Refines R Q → Width E R) :
    Reach E P Q := by
  induction n : P.card using Nat.strong_induction_on generalizing P with
  | h n ih =>
    have start := Reach.start (w P p (.refl _) r)
    rcases r.same_or_join p t with eq|⟨R,j,u⟩
    · exact eq ▸ start
    have le := j.card p
    have l := j.refines
    exact (start.snoc j (w R (p.join j) l u)).trans
      (ih R.card (by omega) (p.join j) u (fun _ z h => w _ z (l.trans h)) rfl)

theorem singles_refine (p : Parts V P) : Refines (singles V) P := by
  intro X x
  obtain ⟨_,h,rfl⟩ := mem_image.mp x
  obtain ⟨_,a,m⟩ := p.cover h
  exact ⟨_,a,singleton_subset_iff.mpr m⟩

namespace Pattern

variable (h : Pattern L q) (c : Clones L J a b)
include h c

theorem red (u : X ∈ L) (v : Y ∈ L) (m : A ⊆ duo a b X) (n : B ⊆ duo a b Y)
    (r : Red (wiring L J a b q) A B) : Y ≠ X ∧ Both (q X Y) ∧ a Y ∈ B := by
  obtain ⟨x,i,y,j,e⟩ := (red_iff.mp r).2
  obtain ⟨ne,_,k⟩ := (h.adj c u v (m i) (n j)).mp e
  have t := r.mono m n
  unfold Red at t
  rw [h.colors c u v ne] at t
  exact ⟨ne.symm,t,(k t.1).2 ▸ j⟩

theorem prepare : Reach (wiring L J a b q) (singles (flat (L.image (duo a b))))
    (L.image (duo a b)) := by
  have p := c.parts (Subset.refl _)
  apply (singles_refine p).realize (singles_parts _) p
  intro R r _ u A m
  obtain ⟨_,z,l⟩ := u m
  obtain ⟨X,x,rfl⟩ := mem_image.mp z
  apply le_trans _ (h.degree x)
  apply card_le_card_of_surjOn (fun Y => block R (a Y))
  intro B k
  obtain ⟨s,_,t⟩ := mem_redSet.mp k
  obtain ⟨_,v,n⟩ := u s
  obtain ⟨Y,y,rfl⟩ := mem_image.mp v
  obtain ⟨ne,d,i⟩ := h.red c x y l n t
  exact ⟨_,mem_filter.mpr ⟨y,ne,d⟩,r.block_eq s i⟩

end Pattern
end
end Lax715214Proofs
