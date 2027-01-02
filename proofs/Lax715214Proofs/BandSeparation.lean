import Lax715214Proofs.BandDistinguish

namespace Lax715214Proofs.Band

open Finset
open scoped Classical

variable {N : ℕ} [NeZero N]

def exclude (a b : Guard N) : Finset (Guard N) :=
  (insert a.1 (insert b.1 (univ.image (seed N)))) ×ˢ univ

omit [NeZero N] in
theorem exclude_size (a b : Guard N) : (exclude a b).card ≤ 8 := by
  rw [exclude,card_product,card_univ,Fintype.card_bool]
  have h : (univ.image (seed N)).card ≤ 2 := card_image_le.trans (by simp)
  exact Nat.mul_le_mul_right _ ((card_insert_le ..).trans (Nat.succ_le_succ
    ((card_insert_le ..).trans (Nat.succ_le_succ h))))

omit [NeZero N] in
theorem outside {a b w : Guard N} (h : w ∉ exclude a b) :
    a.1 ≠ w.1 ∧ b.1 ≠ w.1 ∧ ¬Seed w.1 := by
  simp only [exclude,mem_product,mem_insert,mem_image,mem_univ,true_and,and_true] at h
  exact ⟨fun e => h (.inl e.symm),fun e => h (.inr (.inl e.symm)),fun hs =>
    h (.inr (.inr (by obtain ⟨i,e⟩ := seed_iff.mp hs; exact ⟨i,e.symm⟩)))⟩

theorem guard_differences {a b : Guard N} (ne : a.1 ≠ b.1) :
    Many (fun w => a.1 ≠ w.1 ∧ b.1 ≠ w.1 ∧ ¬(guardEdge a w ↔ guardEdge b w)) 20472 := by
  apply ((proto_different ne).remove _ (exclude_size a b)).sub
  rintro w ⟨diff,d⟩
  obtain ⟨s,t,n⟩ := outside d
  exact ⟨s,t,by rwa [guard_proto s n,guard_proto t n]⟩

/-- Only indices from a small common set in each group can be
used in a pad. Removing those leaves more than the width bound. -/
theorem nonpad_neighbors (a : Guard N) (eligible : Finset Ix) (size : eligible.card ≤ 257) :
    Many (fun w => a.1 ≠ w.1 ∧ guardEdge a w ∧ w.1.2 ∉ eligible) 17870 := by
  apply many_fibers (five (grp a)) grp (k := 3574) (by rw [five_size])
  intro g hg
  let forbid := (eligible ×ˢ (univ : Finset Bool)).image (makeGuard g)
  have small : forbid.card ≤ 514 := by
    apply card_image_le.trans
    rw [card_product,card_univ,Fintype.card_bool]
    omega
  have blocked (w : Guard N) (hw : grp w = g) (e : w.1.2 ∈ eligible) : w ∈ forbid :=
    mem_image.mpr ⟨(w.1.2,w.2),mem_product.mpr ⟨e,mem_univ _⟩,
      by rw [← hw]; rfl⟩
  have both := ((row_many a g hg).remove _ small).remove _ (exclude_size a a)
  obtain ⟨s,hs,t⟩ := both
  refine ⟨s,by omega,?_⟩
  intro w hw
  obtain ⟨⟨⟨eq,h⟩,f⟩,d⟩ := t w hw
  obtain ⟨ne,_,n⟩ := outside d
  exact ⟨eq,ne,(guard_proto ne n).mpr h,fun e => f (blocked w eq e)⟩

end Lax715214Proofs.Band
