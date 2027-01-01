import Lax715214Proofs.Patchwork

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V T C X Y Z : Vertices} {P F K : Family}
    {b : Vertices → Vertices}

namespace Patches

variable (h : Patches E V T P F b C)
include h

theorem different (x : X ∈ P) (y : Y ∈ F) (K : Family) : augment b K X ≠ b Y := by
  obtain ⟨_,m⟩ := h.old.ne x
  exact fun e => disjoint_left.mp h.apart (h.old.sub x m)
    (h.add.sub (h.bij.mem y) (e ▸ augment_sub b K X m))

theorem step (l : K ⊆ F) (x : X ∈ F) (n : X ∉ K) :
    Join (patch P F b K) (patch P F b (insert X K)) := by
  have eq : augment b K X = X := if_neg n
  have j := h.bij_aug l
  have a := j.mem (h.sub x)
  rw [eq] at a
  refine ⟨X,mem_union_left _ a,b X,mem_union_right _
    (mem_image_of_mem b (mem_sdiff.mpr ⟨x,n⟩)),by simpa only [eq] using h.different (h.sub x) x K,?_⟩
  have same (Y) (y : Y ≠ X) : augment b (insert X K) Y = augment b K Y := by
    simp [augment,y]
  have added : augment b (insert X K) X = X ∪ b X := if_pos (mem_insert_self _ _)
  ext Y
  rw [mem_merge]
  constructor
  · intro y
    rcases mem_union.mp y with m|m
    · obtain ⟨Z,z,rfl⟩ := mem_image.mp m
      by_cases e : Z = X
      · exact .inl (e.symm ▸ added)
      rw [same _ e]
      exact .inr ⟨mem_union_left _ (j.mem z),fun k => e (j.inj z (h.sub x) (k.trans eq.symm)),
        h.different z x K⟩
    obtain ⟨Z,z,rfl⟩ := mem_image.mp m
    obtain ⟨u,v⟩ := mem_sdiff.mp z
    exact .inr ⟨mem_union_right _ (mem_image_of_mem b (mem_sdiff.mpr
      ⟨u,fun t => v (mem_insert_of_mem t)⟩)),fun k => h.different (h.sub x) u K (eq.trans k.symm),
      fun k => v (mem_insert.mpr (.inl (h.bij.inj u x k)))⟩
  rintro (rfl|⟨y,m,r⟩)
  · exact mem_union_left _ (mem_image.mpr ⟨_,h.sub x,added⟩)
  rcases mem_union.mp y with u|u
  · obtain ⟨Z,z,rfl⟩ := mem_image.mp u
    have ne : Z ≠ X := fun k => m ((congrArg (augment b K) k).trans eq)
    exact mem_union_left _ (mem_image.mpr ⟨_,z,same _ ne⟩)
  obtain ⟨Z,z,rfl⟩ := mem_image.mp u
  obtain ⟨u,v⟩ := mem_sdiff.mp z
  exact mem_union_right _ (mem_image_of_mem b (mem_sdiff.mpr ⟨u,fun k =>
    (mem_insert.mp k).elim (fun e => r (congrArg b e)) v⟩))

theorem before (w : Width E P) (l : K ⊆ F) (skip : C ∉ K) :
    Reach E (P ∪ F.image b) (patch P F b K) := by
  induction K using Finset.induction_on with
  | empty =>
    rw [patch_start]
    exact .start (by simpa using h.width (empty_subset _) (by simp) w)
  | @insert X K n ih =>
    obtain ⟨x,u⟩ := insert_subset_iff.mp l
    exact (ih u (fun k => skip (mem_insert_of_mem k))).snoc (h.step u x n) (h.width l skip w)

theorem attach (w : Width E P) : Reach E (P ∪ F.image b) (P.image (augment b F)) := by
  rw [← patch_end]
  by_cases c : C ∈ F
  · have s := h.before w (erase_subset C F) (notMem_erase _ _)
    have j := h.step (erase_subset C F) c (notMem_erase _ _)
    rw [insert_erase c] at j
    exact s.snoc j (by rw [patch_end]; exact (h.sim (Subset.refl _)).width w)
  exact h.before w (Subset.refl _) c

theorem finish (w : Width E P) (f : Finish E P) : Finish E (P ∪ F.image b) := by
  have z := h.attach w
  have p := z.parts (h.old.union h.add h.apart)
  obtain ⟨R,k,l⟩ := (h.sim (Subset.refl _)).finish h.old p f
  exact ⟨_,z.trans k,l⟩

end Patches
end
end Lax715214Proofs
