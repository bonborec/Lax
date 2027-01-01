import Lax715214Proofs.Unplug
import Lax715214Proofs.Replacement

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W J X Y D T S : Vertices} {P Q L K R M N : Family}
    {k : ℕ} {g f b : Vertices → Vertices} {c : Seed}

theorem spread_in (p : Parts V P) (r : Parts V R) (u : Refines P R)
    (x : X ∈ R) (a : Y ∈ P) (l : Y ⊆ X) (b : Vertices → Vertices) : b Y ⊆ spread P b X :=
  fun _ m => (spread_mem p r u x).mpr ⟨_,a,l,m⟩

theorem spread_iff (p : Parts V P) (q : Parts W Q) (h : Bij P Q b)
    (r : Parts V R) (u : Refines P R) (x : X ∈ R) (a : Y ∈ P) :
    b Y ⊆ spread P b X ↔ Y ⊆ X := by
  refine ⟨fun l => ?_,fun l => spread_in p r u x a l b⟩
  obtain ⟨_,m⟩ := q.ne (h.mem a)
  obtain ⟨Z,z,i,j⟩ := (spread_mem p r u x).mp (l m)
  rwa [h.inj a z (q.unique (h.mem a) (h.mem z) m j)]

theorem spread_data (p : Parts V (singles D ∪ M)) (q : Parts W (singles D ∪ N))
    (h : Bij (singles D ∪ M) (singles D ∪ N) b)
    (same : ∀ X ∈ singles D, b X = X)
    (r : Parts V R) (u : Refines (singles D ∪ M) R) (x : X ∈ R) :
    spread (singles D ∪ M) b X ∩ D = X ∩ D := by
  ext v
  rw [mem_inter,mem_inter]
  by_cases a : v ∈ D
  · have m : ({v} : Vertices) ∈ singles D := mem_image_of_mem _ a
    have e := spread_iff p q h r u x (mem_union_left M m)
    rw [same _ m,singleton_subset_iff,singleton_subset_iff] at e
    rw [e]
  simp [a]

theorem Matched.fix (m : Matched E S D T c P Q b) (q : Parts (T ∪ c.1) Q)
    (dj : Disjoint D c.1) (x : X ∈ P) (l : X ⊆ c.1) : b X = X := by
  have n : ¬ (b X ∩ T).Nonempty := by
    rw [← m.data x]
    rintro ⟨v,h⟩
    exact disjoint_right.mp dj (l (mem_inter.mp h).1) (mem_inter.mp h).2
  have a : b X ⊆ c.1 := by
    intro v h
    exact (mem_union.mp (q.sub (m.bij.mem x) h)).resolve_left fun k => n ⟨_,mem_inter.mpr ⟨h,k⟩⟩
  simpa only [inter_eq_left.mpr l,inter_eq_left.mpr a] using (m.aux x).symm

theorem Bij.cancel (h : Bij (P ∪ R) (Q ∪ R) b) (f : ∀ X ∈ R, b X = X)
    (p : Disjoint P R) (q : Disjoint Q R) : Bij P Q b := by
  constructor
  · intro X u
    have x := mem_union_left R u
    refine (mem_union.mp (h.mem x)).resolve_right fun v => disjoint_left.mp p u ?_
    have e := h.inj x (mem_union_right P v) (f _ v).symm
    exact e.symm ▸ v
  · intro X Y u v
    exact h.inj (mem_union_left _ u) (mem_union_left _ v)
  intro Y y
  obtain ⟨X,x,rfl⟩ := h.onto (mem_union_left _ y)
  exact ⟨_,(mem_union.mp x).resolve_right (fun k => disjoint_left.mp q y
    ((f X k).symm ▸ k)),rfl⟩

end
end Lax715214Proofs
