import Lax334601Proofs.Flat.Closed
import Lax334601Proofs.Flat.Instance
import Lax334601Proofs.Ram.Indexing

/-!
The body vertices of the instance tree, written with natural indices of the input:
the eligible triples, then a spine whose shapes all have `2b` leaves.
-/

namespace Lax334601Proofs.CW7.Flat

set_option autoImplicit false

open Shape Numbers Lax833301.ThreePartition
open Lax334601Proofs.Indexing (Instance.a)

variable (Q : Lax833301.ThreePartition.Instance)

/-- The eligible triples of indices. -/
def ntriples : List (ℕ × ℕ × ℕ) :=
  (List.range (3 * Q.m)).flatMap fun i => (List.range (3 * Q.m)).flatMap fun j =>
    (List.range (3 * Q.m)).flatMap fun k =>
      if Instance.a Q i + Instance.a Q j + Instance.a Q k = Q.b then [(i, j, k)] else []

def val3 (p : Ix Q × Ix Q × Ix Q) : ℕ × ℕ × ℕ := (p.1.val, p.2.1.val, p.2.2.val)

variable {Q}

theorem size_eq (i : Ix Q) : Q.size i = Instance.a Q i.val := by
  simp [Instance.a, i.isLt]

theorem triples_map : (triples Q).map (val3 Q) = ntriples Q := by
  have row : ∀ (i : Ix Q) (M : List (Ix Q × Ix Q)),
      ((M.map (Prod.mk i)).filter fun p : Ix Q × Ix Q × Ix Q =>
          decide (Q.size p.1 + Q.size p.2.1 + Q.size p.2.2 = Q.b)).map (val3 Q) =
        M.flatMap fun jk =>
          if Instance.a Q i.val + Instance.a Q jk.1.val + Instance.a Q jk.2.val = Q.b
          then [(i.val, jk.1.val, jk.2.val)] else [] := by
    intro i M
    induction M with
    | nil => rfl
    | cons jk M ih =>
      rw [List.map_cons, List.filter_cons, List.flatMap_cons]
      by_cases h : Q.size i + Q.size jk.1 + Q.size jk.2 = Q.b
      · rw [if_pos (by simpa using h), if_pos (by simpa [size_eq] using h), List.map_cons, ih]
        rfl
      · rw [if_neg (by simpa using h), if_neg (by simpa [size_eq] using h), ih]
        rfl
  have key : ∀ (L : List (Ix Q)) (M : List (Ix Q × Ix Q)),
      ((L ×ˢ M).filter fun p : Ix Q × Ix Q × Ix Q =>
          decide (Q.size p.1 + Q.size p.2.1 + Q.size p.2.2 = Q.b)).map (val3 Q) =
        L.flatMap fun i => (M.flatMap fun jk =>
          if Instance.a Q i.val + Instance.a Q jk.1.val + Instance.a Q jk.2.val = Q.b
          then [(i.val, jk.1.val, jk.2.val)] else []) := by
    intro L M
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [show (i :: L) ×ˢ M = M.map (Prod.mk i) ++ L ×ˢ M from rfl, List.filter_append,
        List.map_append, ih, List.flatMap_cons, row]
  rw [triples, key, ntriples, Indexing.indices, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  rw [show List.finRange (3 * Q.m) ×ˢ List.finRange (3 * Q.m) =
      (List.finRange (3 * Q.m)).flatMap (fun j => (List.finRange (3 * Q.m)).map (Prod.mk j)) from rfl,
    List.flatMap_assoc]
  simp only [List.flatMap_map]

theorem count_eq : count Q = (ntriples Q).length := by
  rw [count, ← triples_map, List.length_map]

/-- The `j`-th eligible triple. -/
def tripleAt (Q : Lax833301.ThreePartition.Instance) (j : ℕ) : ℕ × ℕ × ℕ :=
  (ntriples Q).getD j (0, 0, 0)

theorem shapes_getD {j : ℕ} (hj : j < count Q) :
    ((triples Q).map (shapeOf Q)).getD j .leaf =
      tri (Instance.a Q (tripleAt Q j).1) (Instance.a Q (tripleAt Q j).2.1)
        (Instance.a Q (tripleAt Q j).2.2) := by
  have hj' : j < (triples Q).length := hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map, tripleAt,
    ← triples_map, List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map]
  simp [shapeOf, val3, size_eq]

theorem shapes_cap {s : Shape} (hs : s ∈ (triples Q).map (shapeOf Q)) : s.cap = 2 * Q.b := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
  rw [shapeOf, tri_cap (size_pos _) (size_pos _) (size_pos _), mem_triples.mp hp]

theorem offs_tree (o j : ℕ) :
    offs ((triples Q).map (shapeOf Q)) o j = o + 2 * Q.b * min j (count Q) := by
  have hr : ((triples Q).map (shapeOf Q)).map cap = List.replicate (count Q) (2 * Q.b) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [count], fun c hc => ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hc
    exact shapes_cap hs
  rw [offs, List.map_take, hr, List.take_replicate, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-! ## The closed form -/

/-- The vertices of an element tree. -/
def elemB (a : ℕ) (p : ℕ × ℕ) (e : ℕ) : List FB :=
  locals p e (e + a) (e + 2 * a) ++
    (combB (a - 1) (e, e + 2 * a) e ++ combB (a - 1) (e, e + 2 * a) (e + a))

/-- The vertices of a triple tree. -/
def triB (x y z : ℕ) (p : ℕ × ℕ) (e : ℕ) : List FB :=
  locals p e (e + 2 * x) (e + 2 * (x + y + z)) ++
    (elemB x (e, e + 2 * (x + y + z)) e ++
      (locals (e, e + 2 * (x + y + z)) (e + 2 * x) (e + 2 * x + 2 * y) (e + 2 * (x + y + z)) ++
        (elemB y (e + 2 * x, e + 2 * (x + y + z)) (e + 2 * x) ++
          elemB z (e + 2 * x, e + 2 * (x + y + z)) (e + 2 * x + 2 * y))))

theorem bodies_elem {a : ℕ} (ha : 0 < a) (p : ℕ × ℕ) (e : ℕ) :
    bodies (elem a) p e = elemB a p e := by
  show bodies (Shape.fork (comb (a - 1)) (comb (a - 1))) p e = _
  rw [bodies, comb_cap, bodies_comb, bodies_comb, elemB,
    show a - 1 + 1 = a by omega, show e + a + a = e + 2 * a by omega]

theorem bodies_tri {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (p : ℕ × ℕ) (e : ℕ) :
    bodies (tri x y z) p e = triB x y z p e := by
  show bodies (Shape.fork (elem x) (Shape.fork (elem y) (elem z))) p e = _
  rw [bodies, bodies, Shape.cap, elem_cap hx, elem_cap hy, elem_cap hz, bodies_elem hx,
    bodies_elem hy, bodies_elem hz, triB,
    show e + 2 * x + (2 * y + 2 * z) = e + 2 * (x + y + z) by omega,
    show e + 2 * x + 2 * y + 2 * z = e + 2 * (x + y + z) by omega]

variable (Q) in
/-- The parent of spine node `j`. -/
def sparQ (j : ℕ) : ℕ × ℕ := if j = 0 then (0, 0) else (2 * Q.b * (j - 1), 2 * Q.b * count Q)

variable (Q) in
/-- The parent of the `j`-th triple tree. -/
def tparQ (j : ℕ) : ℕ × ℕ := if j + 1 < count Q then (2 * Q.b * j, 2 * Q.b * count Q) else sparQ Q j

variable (Q) in
def treeStep (j : ℕ) : List FB :=
  (if j + 1 < count Q then
    locals (sparQ Q j) (2 * Q.b * j) (2 * Q.b * (j + 1)) (2 * Q.b * count Q) else []) ++
  triB (Instance.a Q (tripleAt Q j).1) (Instance.a Q (tripleAt Q j).2.1)
    (Instance.a Q (tripleAt Q j).2.2) (tparQ Q j) (2 * Q.b * j)

variable (Q) in
def treeB : List FB :=
  if count Q = 0 then leafs (0, 0) 0 else (List.range (count Q)).flatMap (treeStep Q)

theorem a_pos {i : ℕ} (h : i < 3 * Q.m) : 0 < Instance.a Q i := by
  rw [Instance.a, dif_pos h]; exact size_pos _

theorem tripleAt_lt {j : ℕ} (hj : j < count Q) :
    (tripleAt Q j).1 < 3 * Q.m ∧ (tripleAt Q j).2.1 < 3 * Q.m ∧ (tripleAt Q j).2.2 < 3 * Q.m := by
  have hj' : j < (triples Q).length := hj
  rw [tripleAt, ← triples_map, List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map]
  simp [val3]

theorem bodies_tree : bodies (tree Q) (0, 0) 0 = treeB Q := by
  rw [tree, treeB]
  split_ifs with h0
  · rw [count, List.length_eq_zero_iff] at h0
    rw [h0]; rfl
  · obtain ⟨t, ts, ht⟩ := List.exists_cons_of_ne_nil (fun h : triples Q = [] => h0 (by rw [count, h]; rfl))
    have hlen : ((triples Q).map (shapeOf Q)).length = count Q := by simp [count]
    rw [ht, List.map_cons, bodies_spine, ← List.map_cons, ← ht, spineB, hlen]
    refine List.flatMap_congr fun j hj => ?_
    rw [List.mem_range] at hj
    obtain ⟨h1, h2, h3⟩ := tripleAt_lt hj
    have hs : spar ((triples Q).map (shapeOf Q)) (0, 0) 0 j = sparQ Q j := by
      simp only [spar, sparQ, offs_tree, hlen]
      split_ifs
      · rfl
      · simp only [Prod.mk.injEq, min_eq_left (show j - 1 ≤ count Q by omega), min_self]
        omega
    have ht : tpar ((triples Q).map (shapeOf Q)) (0, 0) 0 j = tparQ Q j := by
      simp only [tpar, tparQ, hlen, hs, offs_tree, min_self, min_eq_left hj.le]
      split_ifs <;> simp
    rw [spineStep, treeStep, hlen, shapes_getD hj, ht, offs_tree, min_eq_left hj.le,
      bodies_tri (a_pos h1) (a_pos h2) (a_pos h3)]
    congr 1
    split_ifs with h
    · rw [hs, offs_tree, offs_tree, min_eq_left (show j + 1 ≤ count Q by omega), min_self]
      simp
    · rfl
    · rw [Nat.zero_add]

theorem tree_cap : (tree Q).cap = if count Q = 0 then 1 else 2 * Q.b * count Q := by
  rw [tree]
  split_ifs with h0
  · rw [count, List.length_eq_zero_iff] at h0
    rw [h0]; rfl
  · obtain ⟨t, ts, ht⟩ := List.exists_cons_of_ne_nil (fun h : triples Q = [] => h0 (by rw [count, h]; rfl))
    have hlen : ((triples Q).map (shapeOf Q)).length = count Q := by simp [count]
    have := offs_length (shapeOf Q t) (ts.map (shapeOf Q)) 0
    rw [← List.map_cons, ← ht, offs_tree, hlen, min_self, Nat.zero_add] at this
    rw [this, Nat.zero_add]

theorem itemSize_eq (i : ℕ) :
    itemSize Q i = if i < 3 * Q.m then 2 * Instance.a Q i else 2 * Q.b := by
  unfold itemSize
  split_ifs with h <;> simp [Instance.a, h]

end Lax334601Proofs.CW7.Flat
