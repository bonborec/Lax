import Lax334601Proofs.Indexing
namespace Lax334601Proofs.Packing
open Lax334601Proofs.Indexing

def cost (A : Instance) (j : Nat) := 14 * A.a j - 3

theorem bin_bounds (A : Instance) (xs : List Nat)
    (valid : ∀ j ∈ xs, j < 3*A.m) :
    14 * (xs.map A.a).sum = (xs.map (cost A)).sum + 3*xs.length ∧
    (A.b+1)*xs.length ≤ 4*(xs.map A.a).sum ∧
    2*(xs.map A.a).sum + xs.length ≤ A.b*xs.length := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    have h := A.bounds j (valid j (by simp))
    have r := ih (fun i hi => valid i (by simp [hi]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    unfold cost at *
    omega

theorem capacity (A : Instance) (xs : List Nat)
    (valid : ∀ j ∈ xs, j < 3*A.m)
    (cap : (xs.map (cost A)).sum ≤ 14*A.b) :
    (xs.map A.a).sum ≤ A.b ∧ ((xs.map A.a).sum = A.b → xs.length = 3) := by
  obtain ⟨h,h₁,h₂⟩ := bin_bounds A xs valid
  rw [Nat.add_mul, Nat.one_mul] at h₁
  have small : xs.length ≤ 3 := by
    apply Classical.byContradiction
    intro hbig
    have := Nat.mul_le_mul_left A.b (show 4 ≤ xs.length by omega)
    omega
  have pos := A.bounds 0 (by have := A.nonempty; omega)
  refine ⟨by omega, fun he => ?_⟩
  apply Classical.byContradiction
  intro hne
  have := Nat.mul_le_mul_left A.b (show xs.length ≤ 2 by omega)
  have hz : xs.length = 0 := by omega
  simp [List.length_eq_zero_iff.mp hz] at he
  omega

def bin (f : Nat → Nat) (xs : List Nat) (q : Nat) :=
  xs.filter fun j => f j == q

theorem split_sum (a f : Nat → Nat) (xs : List Nat) (m : Nat) :
    ((List.range m).map fun q => ((bin f xs q).map a).sum).sum =
    ((xs.filter fun j => decide (f j < m)).map a).sum := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, bin]
    clear ih
    induction xs with
    | nil => simp
    | cons j xs ih =>
      simp only [List.filter_cons]
      rcases Nat.lt_trichotomy (f j) m with h|h|h
      · simp [h, Nat.ne_of_lt h, Nat.lt_succ_of_lt h, Nat.add_assoc]
        simpa using ih
      · simp [h, Nat.add_left_comm]
        simpa using ih
      · simp [Nat.not_lt.mpr (Nat.le_of_lt h), Nat.ne_of_gt h, Nat.not_lt.mpr h, ih]

theorem tight (xs : List Nat) (b : Nat) (cap : ∀ i ∈ xs, i ≤ b)
    (total : xs.sum = xs.length*b) : ∀ i ∈ xs, i = b := by
  have bound (ys : List Nat) (h : ∀ i ∈ ys, i ≤ b) : ys.sum ≤ ys.length*b := by
    induction ys with
    | nil => simp
    | cons j ys ih =>
      simp at h
      rw [List.sum_cons, List.length_cons, Nat.succ_mul]
      have := ih h.2
      omega
  induction xs with
  | nil => simp
  | cons j xs ih =>
    simp at cap
    rw [List.sum_cons, List.length_cons, Nat.succ_mul] at total
    have := bound xs cap.2
    simp only [List.forall_mem_cons]
    exact ⟨by omega, ih cap.2 (by omega)⟩

theorem recover (A : Instance) (f : Nat → Nat)
    (hf : ∀ j, j < 3*A.m → f j < A.m)
    (cap : ∀ q, q < A.m →
      ((bin f (List.range (3*A.m)) q).map (cost A)).sum ≤ 14*A.b) :
    Solves A := by
  apply (indexed A).mpr
  let xs := List.range (3*A.m)
  let load := fun q => ((bin f xs q).map A.a).sum
  have hc (q) (hq : q < A.m) := capacity A (bin f xs q)
    (fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1) (cap q hq)
  have he : xs.filter (fun j => decide (f j < A.m)) = xs :=
    List.filter_eq_self.mpr fun j hj => decide_eq_true (hf j (List.mem_range.mp hj))
  have hs : ((List.range A.m).map load).sum = ((List.range A.m).map load).length*A.b := by
    unfold load
    rw [split_sum, he, List.length_map, List.length_range]
    exact A.sum_weights
  have ht := tight _ A.b (by
    intro i hi
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
    exact (hc q (List.mem_range.mp hq)).1) hs
  refine ⟨f,hf,fun q hq => ?_⟩
  have h := ht (load q) (List.mem_map.mpr ⟨q,List.mem_range.mpr hq,rfl⟩)
  exact ⟨(hc q hq).2 h,h⟩

end Lax334601Proofs.Packing
