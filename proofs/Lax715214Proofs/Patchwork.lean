import Lax715214Proofs.Waiting

/-! Attaching a small family of new parts. Each leaf of a red star
can be joined to its copy before the center is joined to its copy. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def augment (b : Vertices → Vertices) (K : Family) (X : Vertices) :=
  if X ∈ K then X ∪ b X else X

def patch (P F : Family) (b : Vertices → Vertices) (K : Family) :=
  P.image (augment b K) ∪ (F \ K).image b

structure Patches (E : Edges) (V T : Vertices) (P F : Family)
    (b : Vertices → Vertices) (C : Vertices) : Prop where
  old : Parts V P
  add : Parts T (F.image b)
  apart : Disjoint V T
  sub : F ⊆ P
  bij : Bij F (F.image b) b
  size : F.card ≤ 3
  clear : Clear E P (F.image b)
  leaves : ∀ ⦃X⦄, X ∈ F → X ≠ C → ∀ ⦃Y⦄, Y ∈ redSet E P X → Y = C
  fit : ∀ ⦃X⦄, X ∈ P → ∀ ⦃Y⦄, Y ∈ P → X ≠ Y →
    color E (augment b F X) (augment b F Y) ⊆ color E X Y

variable {E : Edges} {V T C X Y Z : Vertices} {P F K : Family}
    {b : Vertices → Vertices}

theorem augment_sub (b : Vertices → Vertices) (K : Family) (X : Vertices) :
    X ⊆ augment b K X := by unfold augment; split <;> simp

theorem augment_mono (b : Vertices → Vertices) (l : K ⊆ F) (X : Vertices) :
    augment b K X ⊆ augment b F X := by
  by_cases a : X ∈ K
  · simp [augment,a,l a]
  rw [augment,if_neg a]
  exact augment_sub _ _ _

theorem augment_added (b : Vertices → Vertices) (a : X ∈ F) : b X ⊆ augment b F X := by
  simp [augment,a]

@[simp] theorem patch_start (P F : Family) (b : Vertices → Vertices) :
    patch P F b ∅ = P ∪ F.image b := by simp [patch,show augment b ∅ = id by funext X; simp [augment]]

@[simp] theorem patch_end (P F : Family) (b : Vertices → Vertices) :
    patch P F b F = P.image (augment b F) := by simp [patch]

namespace Patches

variable (h : Patches E V T P F b C)
include h

theorem bij_aug (l : K ⊆ F) : Bij P (P.image (augment b K)) (augment b K) := by
  apply Bij.of_inj
  intro X Y x y e
  obtain ⟨v,m⟩ := h.old.ne x
  have g : v ∈ augment b K Y := e ▸ augment_sub b K X m
  have n := disjoint_left.mp h.apart (h.old.sub x m)
  apply h.old.unique x y m
  unfold augment at g
  split at g
  · rename_i k
    exact (mem_union.mp g).resolve_right (fun z => n (h.add.sub (h.bij.mem (l k)) z))
  exact g

theorem sim (l : K ⊆ F) : Simulates E E P (P.image (augment b K)) (augment b K) :=
  ⟨h.bij_aug l,fun X x Y y n =>
    (color_mono E (augment_mono b l X) (augment_mono b l Y)).trans (h.fit x y n)⟩

theorem red_added (l : K ⊆ F) (x : X ∈ P) (y : Y ∈ F \ K)
    (r : Red E (augment b K X) (b Y)) : X ∈ K ∧ Y ∈ redSet E P X := by
  obtain ⟨u,n⟩ := mem_sdiff.mp y
  have k : X ∈ K := by
    by_contra v
    rw [augment,if_neg v] at r
    exact h.clear x (h.bij.mem u) r
  have ne : X ≠ Y := fun e => n (e ▸ k)
  have f := h.fit x (h.sub u) ne
  have q := r.mono (augment_mono b l X) (augment_added b u)
  exact ⟨k,mem_redSet.mpr ⟨h.sub u,ne.symm,f q.1,f q.2⟩⟩

theorem degree_old (l : K ⊆ F) (skip : C ∉ K) (w : Width E P) (x : X ∈ P) :
    (redSet E (patch P F b K) (augment b K X)).card ≤ 2 := by
  by_cases k : X ∈ K
  · have leaf := h.leaves (l k) (fun e => skip (e ▸ k))
    refine le_trans (card_le_card (t := {augment b K C,b C}) ?_) (by exact (card_insert_le _ _).trans (by simp))
    intro Y y
    obtain ⟨a,n,r⟩ := mem_redSet.mp y
    rcases mem_union.mp a with u|u
    · obtain ⟨Z,z,rfl⟩ := mem_image.mp u
      have ne : Z ≠ X := fun e => n (congrArg (augment b K) e)
      have t := (h.sim l).sub x z ne.symm
      have e := leaf (mem_redSet.mpr ⟨z,ne,t r.1,t r.2⟩)
      rw [e]
      exact mem_insert_self _ _
    obtain ⟨Z,z,rfl⟩ := mem_image.mp u
    rw [leaf (h.red_added l x z r).2]
    exact mem_insert_of_mem (mem_singleton_self _)
  apply le_trans _ ((h.sim l).width w ((h.bij_aug l).mem x))
  apply card_le_card
  intro Y y
  obtain ⟨a,n,r⟩ := mem_redSet.mp y
  refine mem_redSet.mpr ⟨(mem_union.mp a).resolve_right ?_,n,r⟩
  rintro a
  obtain ⟨Z,z,rfl⟩ := mem_image.mp a
  exact k (h.red_added l x z r).1

theorem degree_new (l : K ⊆ F) (x : X ∈ F \ K) :
    (redSet E (patch P F b K) (b X)).card ≤ 2 := by
  obtain ⟨u,n⟩ := mem_sdiff.mp x
  have bound : (F.erase X).card ≤ 2 := by
    rw [card_erase_of_mem u]
    have := h.size
    omega
  apply le_trans _ bound
  apply card_le_card_of_surjOn (fun Y => if Y ∈ K then augment b K Y else b Y)
  intro Y y
  obtain ⟨a,m,r⟩ := mem_redSet.mp y
  rcases mem_union.mp a with z|z
  · obtain ⟨Z,c,rfl⟩ := mem_image.mp z
    have k := (h.red_added l c x r.symm).1
    exact ⟨Z,mem_erase.mpr ⟨fun e => n (e ▸ k),l k⟩,if_pos k⟩
  obtain ⟨Z,c,rfl⟩ := mem_image.mp z
  exact ⟨Z,mem_erase.mpr ⟨fun e => m (congrArg b e),(mem_sdiff.mp c).1⟩,if_neg (mem_sdiff.mp c).2⟩

theorem width (l : K ⊆ F) (skip : C ∉ K) (w : Width E P) : Width E (patch P F b K) := by
  intro X x
  rcases mem_union.mp x with y|y
  · obtain ⟨_,u,rfl⟩ := mem_image.mp y
    exact h.degree_old l skip w u
  obtain ⟨_,u,rfl⟩ := mem_image.mp y
  exact h.degree_new l u

end Patches
end
end Lax715214Proofs
