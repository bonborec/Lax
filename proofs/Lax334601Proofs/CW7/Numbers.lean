import Lax334601Proofs.CW7.Pack
import Lax833301.ThreePartition
import Mathlib.Tactic.Linarith

/-! The reduction from 3-Partition to packing items in a tree. Every triple
of indices whose sizes sum to the target gets a triple tree; the large items
fill the triple trees not used by the partition. -/

namespace Lax334601Proofs.CW7
set_option autoImplicit false

variable {I : Type} [DecidableEq I]

/-! ## Volume -/

namespace Place
variable {n : I → ℕ}

theorem volume {t : Shape} {U : Finset I} (h : Place n t U) : ∑ i ∈ U, n i ≤ t.cap := by
  induction h with
  | empty => simp
  | single _ _ h => simpa
  | fork d _ _ ia ib =>
    rw [Finset.sum_union d]
    exact Nat.add_le_add ia ib

end Place

/-- A packing that fills every leaf. -/
def Exact (n : I → ℕ) (t : Shape) (U : Finset I) : Prop :=
  Place n t U ∧ ∑ i ∈ U, n i = t.cap

namespace Exact
variable {n : I → ℕ}

theorem nonempty {t : Shape} {U : Finset I} (h : Exact n t U) : U.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  have := t.positive
  have := h.2
  simp_all

theorem le {t : Shape} {U : Finset I} (h : Exact n t U) {i : I} (hi : i ∈ U) : n i ≤ t.cap :=
  h.2 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi

theorem fork {l r : Shape} {U : Finset I} (h : Exact n (.fork l r) U) :
    (∃ i, U = {i} ∧ n i = l.cap + r.cap) ∨
    ∃ A B, Disjoint A B ∧ U = A ∪ B ∧ Exact n l A ∧ Exact n r B := by
  obtain ⟨p, e⟩ := h
  cases p with
  | empty =>
    have := l.positive
    simp [Shape.cap] at e
    omega
  | single _ i _ =>
    left
    exact ⟨i, rfl, by simpa [Shape.cap] using e⟩
  | fork d a b =>
    right
    rename_i A B
    have va := a.volume
    have vb := b.volume
    rw [Finset.sum_union d] at e
    change _ = l.cap + r.cap at e
    exact ⟨A, B, d, rfl, ⟨a, by omega⟩, ⟨b, by omega⟩⟩

end Exact

/-! ## The shapes -/

namespace Numbers

def comb : ℕ → Shape
  | 0 => .leaf
  | k + 1 => .fork .leaf (comb k)

theorem comb_cap : ∀ k, (comb k).cap = k + 1
  | 0 => rfl
  | k + 1 => by simp [comb, Shape.cap, comb_cap k]; omega

/-- An element tree with `2a` leaves whose children have `a` leaves. -/
def elem (a : ℕ) : Shape := .fork (comb (a - 1)) (comb (a - 1))

theorem elem_cap {a : ℕ} (h : 0 < a) : (elem a).cap = 2 * a := by
  simp [elem, Shape.cap, comb_cap]; omega

def tri (x y z : ℕ) : Shape := .fork (elem x) (.fork (elem y) (elem z))

theorem tri_cap {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (tri x y z).cap = 2 * (x + y + z) := by
  simp [tri, Shape.cap, elem_cap hx, elem_cap hy, elem_cap hz]; ring

def spine : List Shape → Shape
  | [] => .leaf
  | [s] => s
  | s :: r :: rest => .fork s (spine (r :: rest))

/-! ## Exact packings of the shapes -/

variable {n : I → ℕ} {b : ℕ}

/-- No item fits below an element root. -/
theorem elem_exact (big : ∀ i, b < 2 * n i) {a : ℕ} (ha : 0 < a) (hab : 2 * a < b)
    {U : Finset I} (h : Exact n (elem a) U) : ∃ i, U = {i} ∧ n i = 2 * a := by
  rcases h.fork with ⟨i, rfl, e⟩ | ⟨A, _, _, _, hA, _⟩
  · exact ⟨i, rfl, by rw [e, comb_cap]; omega⟩
  · obtain ⟨i, hi⟩ := hA.nonempty
    have := hA.le hi
    rw [comb_cap] at this
    have := big i
    omega

/-- A triple tree holds one large item or three items of its element sizes. -/
theorem tri_exact (big : ∀ i, b < 2 * n i) (sizes : ∀ i, n i < b ∨ n i = 2 * b)
    {x y z : ℕ} (hx : b < 4 * x) (hy : b < 4 * y) (hz : b < 4 * z)
    (hx' : 2 * x < b) (hy' : 2 * y < b) (hz' : 2 * z < b)
    {U : Finset I} (h : Exact n (tri x y z) U) :
    (∃ i, U = {i}) ∨ ∃ i j k, U = {i} ∪ ({j} ∪ {k}) ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      n i = 2 * x ∧ n j = 2 * y ∧ n k = 2 * z := by
  rcases h.fork with ⟨i, rfl, _⟩ | ⟨A, B, d, rfl, hA, hB⟩
  · exact .inl ⟨i, rfl⟩
  right
  obtain ⟨i, rfl, ei⟩ := elem_exact big (by omega) hx' hA
  rcases hB.fork with ⟨j, rfl, ej⟩ | ⟨C, D, d', rfl, hC, hD⟩
  · rw [elem_cap (by omega), elem_cap (by omega)] at ej
    rcases sizes j with s | s <;> omega
  obtain ⟨j, rfl, ej⟩ := elem_exact big (by omega) hy' hC
  obtain ⟨k, rfl, ek⟩ := elem_exact big (by omega) hz' hD
  refine ⟨i, j, k, rfl, ?_, ?_, ?_, ei, ej, ek⟩
  · intro e
    subst e
    exact Finset.disjoint_left.mp d (Finset.mem_singleton_self _) (by simp)
  · intro e
    subst e
    exact Finset.disjoint_left.mp d (Finset.mem_singleton_self _) (by simp)
  · intro e
    subst e
    exact Finset.disjoint_left.mp d' (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)

variable {α : Type} (sh : α → Shape)

/-- An exact packing of a spine is an exact packing of each of its trees. -/
theorem spine_exact : ∀ (L : List α), L ≠ [] → (∀ i, ∀ x ∈ L, n i ≤ (sh x).cap) →
    ∀ {U : Finset I}, Exact n (spine (L.map sh)) U →
    ∃ g : I → Fin L.length, ∀ q, Exact n (sh (L.get q)) (U.filter (g · = q))
  | [], h, _, _, _ => (h rfl).elim
  | [x], _, _, U, h => ⟨fun _ => 0, fun q => by
      rw [Fin.fin_one_eq_zero q, Finset.filter_true_of_mem (fun _ _ => rfl)]
      exact h⟩
  | x :: y :: rest, _, fit, U, h => by
    change Exact n (.fork (sh x) (spine ((y :: rest).map sh))) U at h
    rcases Exact.fork h with ⟨i, _, e⟩ | ⟨A, B, d, rfl, hA, hB⟩
    · have := fit i x (by simp)
      have := (spine ((y :: rest).map sh)).positive
      omega
    obtain ⟨g, hg⟩ := spine_exact (y :: rest) (by simp)
      (fun i s hs => fit i s (List.mem_cons_of_mem _ hs)) hB
    refine ⟨fun i => if i ∈ A then 0 else (g i).succ, ?_⟩
    refine Fin.cases ?_ (fun q => ?_)
    · have : (A ∪ B).filter (fun i => (if i ∈ A then 0 else (g i).succ) = 0) = A := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_union]
        by_cases hi : i ∈ A
        · simp [hi]
        · simp [hi, Fin.succ_ne_zero]
      rw [this]
      exact hA
    · have : (A ∪ B).filter (fun i => (if i ∈ A then 0 else (g i).succ) = q.succ) =
          B.filter (g · = q) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_union]
        by_cases hi : i ∈ A
        · simp only [hi, if_true, true_or, true_and]
          constructor
          · intro e; exact absurd e.symm (Fin.succ_ne_zero q)
          · intro ⟨hb, _⟩; exact absurd hb (Finset.disjoint_left.mp d hi)
        · simp [hi]
      rw [this]
      exact hg q

/-- Packings of the trees of a spine give a packing of the spine. -/
theorem spine_place : ∀ (L : List α), L ≠ [] → ∀ (f : Fin L.length → Finset I),
    (∀ q, Place n (sh (L.get q)) (f q)) → (∀ q q', q ≠ q' → Disjoint (f q) (f q')) →
    ∀ {U : Finset I}, (∀ i, i ∈ U ↔ ∃ q, i ∈ f q) → Place n (spine (L.map sh)) U
  | [], h, _, _, _, _, _ => (h rfl).elim
  | [x], _, f, hf, _, U, hU => by
    have : U = f 0 := by
      ext i
      rw [hU]
      exact ⟨fun ⟨q, hq⟩ => Fin.fin_one_eq_zero q ▸ hq, fun h => ⟨0, h⟩⟩
    rw [this]
    exact hf 0
  | x :: y :: rest, _, f, hf, disj, U, hU => by
    let B := Finset.univ.biUnion fun q : Fin (y :: rest).length => f q.succ
    have hB := spine_place (y :: rest) (by simp) (fun q => f q.succ) (fun q => hf q.succ)
      (fun q q' h => disj _ _ (fun e => h (Fin.succ_injective _ e))) (U := B) (by simp [B])
    have hU' : U = f 0 ∪ B := by
      ext i
      rw [hU, Finset.mem_union]
      simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨q, hq⟩
        induction q using Fin.cases with
        | zero => exact .inl hq
        | succ q => exact .inr ⟨q, hq⟩
      · rintro (h | ⟨q, h⟩)
        · exact ⟨0, h⟩
        · exact ⟨q.succ, h⟩
    rw [hU']
    change Place n (.fork (sh x) (spine ((y :: rest).map sh))) _
    refine .fork ?_ (hf 0) hB
    rw [Finset.disjoint_biUnion_right]
    exact fun q _ => disj _ _ (Fin.succ_ne_zero q).symm

theorem spine_cap {c : ℕ} : ∀ (L : List α), L ≠ [] → (∀ x ∈ L, (sh x).cap = c) →
    (spine (L.map sh)).cap = c * L.length
  | [], h, _ => (h rfl).elim
  | [x], _, h => by simpa [spine] using h x (by simp)
  | x :: y :: rest, _, h => by
    change (sh x).cap + (spine ((y :: rest).map sh)).cap = _
    rw [h x (by simp), spine_cap (y :: rest) (by simp) (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    simp only [List.length_cons]
    ring


/-! ## The instance -/

open Lax833301.ThreePartition

section
variable (Q : Instance)

abbrev Ix := Fin (3 * Q.m)

/-- All triples of indices whose sizes sum to the target. -/
def triples : List (Ix Q × Ix Q × Ix Q) :=
  (List.finRange _ ×ˢ (List.finRange _ ×ˢ List.finRange _)).filter
    fun p => Q.size p.1 + Q.size p.2.1 + Q.size p.2.2 = Q.b

def shapeOf (p : Ix Q × Ix Q × Ix Q) : Shape := tri (Q.size p.1) (Q.size p.2.1) (Q.size p.2.2)

def tree : Shape := spine ((triples Q).map (shapeOf Q))

abbrev count : ℕ := (triples Q).length

/-- The small items, one per index, and the large fillers. -/
abbrev Item := Ix Q ⊕ Fin (count Q - Q.m)

def sizes : Item Q → ℕ
  | .inl i => 2 * Q.size i
  | .inr _ => 2 * Q.b

end

variable {Q : Instance}

theorem mem_triples {p : Ix Q × Ix Q × Ix Q} :
    p ∈ triples Q ↔ Q.size p.1 + Q.size p.2.1 + Q.size p.2.2 = Q.b := by
  rcases p with ⟨a, b, c⟩
  simp [triples, List.mem_product]

theorem size_pos (i : Ix Q) : 0 < Q.size i := by
  have := Q.large i
  omega

theorem target_ge : 3 ≤ Q.b := by
  have := Q.small ⟨0, by have := Q.nonempty; omega⟩
  have := size_pos (Q := Q) ⟨0, by have := Q.nonempty; omega⟩
  omega

theorem sizes_pos (x : Item Q) : 0 < sizes Q x := by
  rcases x with i | _
  · have := size_pos i
    simp [sizes]; omega
  · have := target_ge (Q := Q)
    simp [sizes]; omega

theorem shape_cap {p : Ix Q × Ix Q × Ix Q} (h : p ∈ triples Q) : (shapeOf Q p).cap = 2 * Q.b := by
  rw [shapeOf, tri_cap (size_pos _) (size_pos _) (size_pos _), mem_triples.mp h]

theorem sizes_le (x : Item Q) : sizes Q x ≤ 2 * Q.b := by
  rcases x with i | _
  · have := Q.small i
    simp [sizes]; omega
  · simp [sizes]

theorem total : ∑ x : Item Q, sizes Q x = 2 * (Q.m * Q.b) + (count Q - Q.m) * (2 * Q.b) := by
  rw [Fintype.sum_sum_type]
  simp only [sizes, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Finset.mul_sum, Q.total]

/-- Fibers of three indices with the target sum give a partition. -/
theorem positive_of_fibers {k : ℕ} (g : Ix Q → Fin k)
    (h : ∀ q, (∃ i, g i = q) → (Finset.univ.filter (g · = q)).card = 3 ∧
      ∑ i ∈ Finset.univ.filter (g · = q), Q.size i = Q.b) : Q.Positive := by
  classical
  let S := Finset.univ.image g
  have card : Fintype.card S = Q.m := by
    rw [Fintype.card_coe]
    have e := Finset.card_eq_sum_card_image g (Finset.univ : Finset (Ix Q))
    rw [Finset.sum_congr rfl (fun q hq => (h q (by simpa [S] using hq)).1)] at e
    simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul] at e
    change 3 * Q.m = S.card * 3 at e
    omega
  let e : S ≃ Fin Q.m := Fintype.equivFinOfCardEq card
  have mem (i : Ix Q) : g i ∈ S := Finset.mem_image_of_mem g (Finset.mem_univ i)
  refine ⟨fun i => e ⟨g i, mem i⟩, fun j => ?_⟩
  have hf : Finset.univ.filter (fun i => e ⟨g i, mem i⟩ = j) =
      Finset.univ.filter (g · = (e.symm j).1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Equiv.eq_symm_apply, Subtype.ext_iff]
  rw [hf]
  have hj := (e.symm j).2
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hj
  exact h _ hj

/-- A partition gives an exact packing of the items. -/
theorem necessary (h : Place (sizes Q) (tree Q) Finset.univ) : Q.Positive := by
  have vol := h.volume
  rw [total] at vol
  have hb := target_ge (Q := Q)
  have hm := Q.nonempty
  by_cases t0 : triples Q = []
  · have : (tree Q).cap = 1 := by simp [tree, t0, spine, Shape.cap]
    rw [this] at vol
    have : 3 ≤ Q.m * Q.b := le_trans hb (Nat.le_mul_of_pos_left _ hm)
    omega
  have cap : (tree Q).cap = 2 * Q.b * count Q :=
    spine_cap _ _ t0 fun p hp => shape_cap hp
  rw [cap] at vol
  have tm : Q.m ≤ count Q := by
    by_contra c
    have : count Q - Q.m = 0 := by omega
    rw [this] at vol
    have : count Q * (2 * Q.b) < Q.m * (2 * Q.b) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    linarith
  have ex : Exact (sizes Q) (tree Q) Finset.univ := ⟨h, by
    rw [total, cap]
    have : count Q = Q.m + (count Q - Q.m) := by omega
    conv_rhs => rw [this]
    ring⟩
  obtain ⟨g, hg⟩ := spine_exact (shapeOf Q) (triples Q) t0
    (fun x p hp => (shape_cap hp).symm ▸ sizes_le x) ex
  refine positive_of_fibers (fun i => g (.inl i)) fun q ⟨i0, hi0⟩ => ?_
  have hp := List.get_mem (triples Q) q
  have trip := hg q
  rw [Finset.filter_congr_decidable] at trip
  have big : ∀ x, Q.b < 2 * sizes Q x := by
    rintro (i | _)
    · have := Q.large i; simp [sizes]; omega
    · simp [sizes]; omega
  have cases : ∀ x, sizes Q x < Q.b ∨ sizes Q x = 2 * Q.b := by
    rintro (i | _)
    · have := Q.small i; simp [sizes]; omega
    · simp [sizes]
  set p := (triples Q).get q
  rcases tri_exact big cases (Q.large p.1) (Q.large p.2.1) (Q.large p.2.2)
    (Q.small p.1) (Q.small p.2.1) (Q.small p.2.2) trip with ⟨x, hx⟩ | ⟨x, y, z, hU, xy, xz, yz, ex, ey, ez⟩
  · exfalso
    have mi : Sum.inl i0 ∈ Finset.univ.filter (g · = q) := by simp [hi0]
    rw [hx, Finset.mem_singleton] at mi
    subst mi
    have := (Exact.le trip (by rw [hx]; exact Finset.mem_singleton_self _))
    rw [shape_cap hp] at this
    have := (Exact.le trip (by rw [hx]; exact Finset.mem_singleton_self _))
    have e := trip.2
    rw [hx, Finset.sum_singleton, shape_cap hp] at e
    have := Q.small i0
    simp [sizes] at e
    omega
  · have small {w : Item Q} {c : ℕ} (hc : 2 * c < Q.b) (e : sizes Q w = 2 * c) :
        ∃ i, w = .inl i ∧ Q.size i = c := by
      rcases w with i | _
      · exact ⟨i, rfl, by simp [sizes] at e; omega⟩
      · simp [sizes] at e; omega
    obtain ⟨a, rfl, sa⟩ := small (Q.small p.1) ex
    obtain ⟨b', rfl, sb⟩ := small (Q.small p.2.1) ey
    obtain ⟨c, rfl, sc⟩ := small (Q.small p.2.2) ez
    have fib : Finset.univ.filter (fun i => g (.inl i) = q) = {a} ∪ ({b'} ∪ {c}) := by
      ext i
      have := congrArg (Sum.inl i ∈ ·) hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Sum.inl.injEq] at this ⊢
      exact Iff.of_eq this
    rw [fib]
    have ab : a ≠ b' := fun e => xy (by rw [e])
    have ac : a ≠ c := fun e => xz (by rw [e])
    have bc : b' ≠ c := fun e => yz (by rw [e])
    refine ⟨?_, ?_⟩
    · rw [Finset.card_union_of_disjoint (by simp [ab, ac]), Finset.card_union_of_disjoint (by simp [bc])]
      simp
    · rw [Finset.sum_union (by simp [ab, ac]), Finset.sum_union (by simp [bc])]
      simp only [Finset.sum_singleton]
      rw [sa, sb, sc, ← add_assoc]
      exact mem_triples.mp hp

/-- A partition gives a packing: each bin takes a triple tree and the large items
take the others. -/
theorem sufficient (h : Q.Positive) : Place (sizes Q) (tree Q) Finset.univ := by
  classical
  obtain ⟨bin, hbin⟩ := h
  have three := fun j => Finset.card_eq_three.mp (hbin j).1
  choose x y z hxy hxz hyz hF using three
  have sum (j) : Q.size (x j) + Q.size (y j) + Q.size (z j) = Q.b := by
    have := (hbin j).2
    rw [hF j, Finset.sum_insert (by simp [hxy j, hxz j]), Finset.sum_insert (by simp [hyz j]),
      Finset.sum_singleton] at this
    omega
  have mem (j) : (x j, y j, z j) ∈ triples Q := mem_triples.mpr (sum j)
  choose p hp using fun j => List.mem_iff_get.mp (mem j)
  have inbin (j) (a : Ix Q) (ha : a = x j ∨ a = y j ∨ a = z j) : bin a = j := by
    have : a ∈ Finset.univ.filter (bin · = j) := by
      rw [hF j]
      rcases ha with rfl | rfl | rfl <;> simp
    simpa using this
  have pinj : Function.Injective p := by
    intro j j' e
    have := congrArg Prod.fst ((hp j).symm.trans ((congrArg _ e).trans (hp j')))
    rw [← inbin j (x j) (.inl rfl), ← inbin j' (x j') (.inl rfl)]
    exact congrArg bin this
  let C := Finset.univ \ Finset.univ.image p
  have cC : Fintype.card C = count Q - Q.m := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, Finset.card_image_of_injective _ pinj, Finset.card_univ, Fintype.card_fin]
  let e : C ≃ Fin (count Q - Q.m) := Fintype.equivFinOfCardEq cC
  have memC {q : Fin (count Q)} (hq : ¬ ∃ j, p j = q) : q ∈ C := by simpa [C] using hq
  let grp (j : Fin Q.m) : Finset (Item Q) := {.inl (x j)} ∪ ({.inl (y j)} ∪ {.inl (z j)})
  let f : Fin (count Q) → Finset (Item Q) := fun q =>
    if hq : ∃ j, p j = q then grp hq.choose else {.inr (e ⟨q, memC hq⟩)}
  have fpos (j : Fin Q.m) : f (p j) = grp j := by
    have hq : ∃ j', p j' = p j := ⟨j, rfl⟩
    simp only [f, dif_pos hq]
    rw [pinj hq.choose_spec]
  have grp_mem {j : Fin Q.m} {w : Item Q} (hw : w ∈ grp j) : ∃ a, w = .inl a ∧ bin a = j := by
    simp only [grp, Finset.mem_union, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, rfl, inbin j _ (.inl rfl)⟩
    · exact ⟨_, rfl, inbin j _ (.inr (.inl rfl))⟩
    · exact ⟨_, rfl, inbin j _ (.inr (.inr rfl))⟩
  refine spine_place (shapeOf Q) (triples Q) (List.ne_nil_of_mem (mem ⟨0, Q.nonempty⟩)) f
    ?_ ?_ ?_
  · intro q
    by_cases hq : ∃ j, p j = q
    · obtain ⟨j, rfl⟩ := hq
      rw [fpos, hp]
      have d1 : Disjoint ({.inl (x j)} : Finset (Item Q)) ({.inl (y j)} ∪ {.inl (z j)}) := by
        simp [hxy j, hxz j]
      have d2 : Disjoint ({.inl (y j)} : Finset (Item Q)) {.inl (z j)} := by simp [hyz j]
      exact .fork d1 (.single _ _ (elem_cap (size_pos _)).ge)
        (.fork d2 (.single _ _ (elem_cap (size_pos _)).ge) (.single _ _ (elem_cap (size_pos _)).ge))
    · simp only [f, dif_neg hq]
      exact .single _ _ (by rw [shape_cap (List.get_mem _ _)]; exact sizes_le _)
  · intro q q' hne
    by_cases hq : ∃ j, p j = q <;> by_cases hq' : ∃ j, p j = q'
    · obtain ⟨j, rfl⟩ := hq
      obtain ⟨j', rfl⟩ := hq'
      rw [fpos, fpos]
      refine Finset.disjoint_left.mpr fun w hw hw' => hne ?_
      obtain ⟨a, rfl, ha⟩ := grp_mem hw
      obtain ⟨a', ea, ha'⟩ := grp_mem hw'
      cases ea
      rw [← ha, ← ha']
    · obtain ⟨j, rfl⟩ := hq
      rw [fpos]
      simp only [f, dif_neg hq']
      refine Finset.disjoint_singleton_right.mpr fun hw => ?_
      obtain ⟨a, ea, _⟩ := grp_mem hw
      cases ea
    · obtain ⟨j', rfl⟩ := hq'
      rw [fpos]
      simp only [f, dif_neg hq]
      refine Finset.disjoint_singleton_left.mpr fun hw => ?_
      obtain ⟨a, ea, _⟩ := grp_mem hw
      cases ea
    · simp only [f, dif_neg hq, dif_neg hq']
      refine Finset.disjoint_singleton.mpr fun ew => hne ?_
      have := e.injective (Sum.inr.inj ew)
      exact congrArg Subtype.val this
  · intro w
    simp only [Finset.mem_univ, true_iff]
    rcases w with a | r
    · refine ⟨p (bin a), ?_⟩
      rw [fpos]
      have : a ∈ Finset.univ.filter (bin · = bin a) := by simp
      rw [hF] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      simp only [grp, Finset.mem_union, Finset.mem_singleton, Sum.inl.injEq]
      exact this
    · have hq : ¬ ∃ j, p j = (e.symm r).1 := by
        have := (Finset.mem_sdiff.mp (e.symm r).2).2
        simpa using this
      refine ⟨(e.symm r).1, ?_⟩
      simp only [f, dif_neg hq, Finset.mem_singleton, Sum.inr.injEq]
      exact (e.apply_symm_apply r).symm

theorem place_iff : Place (sizes Q) (tree Q) Finset.univ ↔ Q.Positive :=
  ⟨necessary, sufficient⟩

end Numbers
end Lax334601Proofs.CW7
