import Lax334601Proofs.Reduction
import Lax334601.CliqueWidth17Hard

namespace Lax334601Proofs.Size
open Lax334601.ThreePartition Lax334601.CliqueWidth17Hard Body Reduction

theorem unary_size (A : Instance) :
    (unary A).length = A.m + A.b + 2 + A.m*A.b + 3*A.m := by
  have aux (l : List ℕ) :
      (l.flatMap fun i => List.replicate i 1 ++ [0]).length = l.sum + l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
        List.sum_cons]
      omega
  unfold unary
  rw [aux]
  simp only [List.sum_cons, A.total, List.length_cons, List.length_map, List.length_range]
  omega

theorem flat_bound {α β : Type} (xs : List α) (f : α → List β) (n : ℕ)
    (h : ∀ i, (f i).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h i
    omega

theorem clock_size (A : Instance) (r : ℕ) : (clockGroup A r).length ≤ 15 := by
  unfold clockGroup
  dsimp only
  split_ifs <;> decide

theorem body_size (A : Instance) : (vertices A).length ≤ 15 + 36 * slots A := by
  have hc := flat_bound (List.range (2*slots A+1))
    (fun r => (clockGroup A r).map (Vertex.clock r)) 15 (by
      intro r
      rw [List.length_map]
      exact clock_size A r)
  rw [List.length_range] at hc
  have hi (l : List ℕ) :
      (l.flatMap fun j => (List.range (14*A.a j)).flatMap fun k =>
        itemRoles.map (Vertex.item j (k+1))).length ≤ 84*(l.map A.a).sum := by
    induction l with
    | nil => simp
    | cons j l ih =>
      have h := flat_bound (List.range (14*A.a j))
        (fun k => itemRoles.map (Vertex.item j (k+1))) 6 (by intro k; rw [List.length_map]; decide)
      rw [List.length_range] at h
      rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      omega
  specialize hi (List.range (3*A.m))
  rw [A.total] at hi
  unfold vertices
  rw [List.length_append]
  unfold slots at *
  omega

theorem output_size (A : Instance) :
    (output A).length ≤ 137 * (44 + 504*(unary A).length) := by
  have h := flat_bound (List.range 137) (fun c => (block A).map fun v => (c,v))
    (block A).length (by simp)
  rw [List.length_range] at h
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  unfold block
  simp only [List.length_append, List.length_map, show roles.length = 11 by rfl,
    show tests.length = 17 by rfl, List.length_cons, List.length_nil, unary_size]
  have hb := body_size A
  unfold slots at hb
  omega

end Lax334601Proofs.Size
