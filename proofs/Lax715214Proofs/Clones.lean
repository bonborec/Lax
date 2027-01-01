import Lax715214Proofs.PlayOutside

/-! Realizing a small colored quotient in an ordinary graph.
Every quotient vertex receives two clones, and a red pair is
represented by just the edge between the two first clones. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

structure Clones (L : Family) (J : Vertices) (a b : Vertices → ℕ) : Prop where
  left : ∀ ⦃X⦄, X ∈ L → a X ∈ J
  right : ∀ ⦃X⦄, X ∈ L → b X ∈ J
  same : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → a X = a Y → X = Y
  other : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → b X = b Y → X = Y
  diff : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → a X ≠ b Y

def duo (a b : Vertices → ℕ) (X : Vertices) : Vertices := {a X,b X}

variable {E : Edges} {V J X Y Z U A B M D T : Vertices} {P Q L K R S : Family}
    {a b : Vertices → ℕ} {x y : ℕ}

theorem clones_exist (l : L.card ≤ 5) (k : J.card = 10) :
    ∃ a b, Clones L J a b := by
  obtain ⟨f,u,s⟩ := Bij.of_card_le (L ×ˢ range 2) J (by rw [card_product,card_range,k];omega)
  have t (X) (h : X ∈ L) (i : ℕ) (m : i < 2) : (X,i) ∈ L ×ˢ range 2 :=
    mem_product.mpr ⟨h,mem_range.mpr m⟩
  refine ⟨fun X => f (X,0),fun X => f (X,1),?_⟩
  exact ⟨fun _ h => s (u.mem (t _ h 0 (by decide))),fun _ h => s (u.mem (t _ h 1 (by decide))),
    fun _ _ h g e => (Prod.mk.inj (u.inj (t _ h 0 (by decide)) (t _ g 0 (by decide)) e)).1,
    fun _ _ h g e => (Prod.mk.inj (u.inj (t _ h 1 (by decide)) (t _ g 1 (by decide)) e)).1,
    fun _ _ h g e => Nat.zero_ne_one
      (Prod.mk.inj (u.inj (t _ h 0 (by decide)) (t _ g 1 (by decide)) e)).2⟩

theorem duo_first (a b : Vertices → ℕ) (X : Vertices) : a X ∈ duo a b X := mem_insert_self _ _
theorem duo_last (a b : Vertices → ℕ) (X : Vertices) : b X ∈ duo a b X :=
  mem_insert_of_mem (mem_singleton_self _)

namespace Clones

variable (h : Clones L J a b)
include h

theorem sub (u : X ∈ L) : duo a b X ⊆ J :=
  insert_subset (h.left u) (singleton_subset_iff.mpr (h.right u))

theorem unique (u : X ∈ L) (v : Y ∈ L) (m : x ∈ duo a b X) (n : x ∈ duo a b Y) : X = Y := by
  simp only [duo,mem_insert,mem_singleton] at m n
  rcases m with rfl|rfl <;> rcases n with n|n
  · exact h.same u v n
  · exact (h.diff u v n).elim
  · exact (h.diff v u n.symm).elim
  exact h.other u v n

theorem inj (u : X ∈ L) (v : Y ∈ L) (e : duo a b X = duo a b Y) : X = Y :=
  h.unique u v (duo_first _ _ X) (e ▸ duo_first _ _ X)

theorem bij (l : K ⊆ L) : Bij K (K.image (duo a b)) (duo a b) :=
  Bij.of_inj _ (fun _ _ u v => h.inj (l u) (l v))

theorem vertices (l : K ⊆ L) : flat (K.image (duo a b)) ⊆ J := by
  intro x m
  obtain ⟨_,u,w⟩ := mem_flat.mp m
  obtain ⟨_,v,rfl⟩ := mem_image.mp u
  exact h.sub (l v) w

theorem parts (l : K ⊆ L) : Parts (flat (K.image (duo a b))) (K.image (duo a b)) := by
  constructor
  · intro A u
    obtain ⟨X,_,rfl⟩ := mem_image.mp u
    exact ⟨_,duo_first _ _ _⟩
  · intro A u x v; exact mem_flat.mpr ⟨_,u,v⟩
  · intro x v; exact mem_flat.mp v
  intro A B u v x m n
  obtain ⟨X,g,rfl⟩ := mem_image.mp u
  obtain ⟨Y,f,rfl⟩ := mem_image.mp v
  rw [h.unique (l g) (l f) m n]

end Clones
end
end Lax715214Proofs
