import Lax334601Proofs.Flat.Lists
import Lax334601Proofs.CW7.Numbers

/-!
Closed forms of the body lists of combs and spines, as loops over a range.
-/

namespace Lax334601Proofs.CW7.Flat

set_option autoImplicit false

open Shape Numbers

/-! ## Combs -/

/-- The parent of fork `i` of a comb with `k` forks at offset `c` below `p`. -/
def cpar (k : ℕ) (p : ℕ × ℕ) (c i : ℕ) : ℕ × ℕ := if i = 0 then p else (c + i - 1, c + k + 1)

/-- Fork `i` of a comb and its left leaf. -/
def combStep (k : ℕ) (p : ℕ × ℕ) (c i : ℕ) : List FB :=
  locals (cpar k p c i) (c + i) (c + i + 1) (c + k + 1) ++ leafs (c + i, c + k + 1) (c + i)

def combB (k : ℕ) (p : ℕ × ℕ) (c : ℕ) : List FB :=
  (List.range k).flatMap (combStep k p c) ++ leafs (cpar k p c k) (c + k)

theorem bodies_comb : ∀ (k : ℕ) (p : ℕ × ℕ) (c : ℕ), bodies (comb k) p c = combB k p c
  | 0, p, c => by simp [comb, bodies, combB, cpar]
  | k + 1, p, c => by
      have ih := bodies_comb k (c, c + 1 + (k + 1)) (c + 1)
      show bodies (Shape.fork .leaf (comb k)) p c = _
      rw [bodies, show Shape.leaf.cap = 1 from rfl, comb_cap, ih, combB]
      conv_rhs => rw [combB, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      have h0 : combStep (k + 1) p c 0 =
          locals p c (c + 1) (c + 1 + (k + 1)) ++ bodies .leaf (c, c + 1 + (k + 1)) c := by
        simp only [combStep, cpar, ↓reduceIte, bodies, Nat.add_zero,
          show c + (k + 1) + 1 = c + 1 + (k + 1) by omega]
      have hs : ∀ i, combStep (k + 1) p c (i + 1) = combStep k (c, c + 1 + (k + 1)) (c + 1) i := by
        intro i
        have : cpar (k + 1) p c (i + 1) = cpar k (c, c + 1 + (k + 1)) (c + 1) i := by
          simp only [cpar]
          split_ifs <;> first | (exfalso; omega) | (simp only [Prod.mk.injEq]; omega)
        simp only [combStep, this, show c + (i + 1) = c + 1 + i by omega,
          show c + (k + 1) + 1 = c + 1 + k + 1 by omega]
      have hl : cpar (k + 1) p c (k + 1) = cpar k (c, c + 1 + (k + 1)) (c + 1) k := by
        simp only [cpar]
        split_ifs <;> first | (exfalso; omega) | (simp only [Prod.mk.injEq]; omega)
      rw [h0, hl, show c + (k + 1) = c + 1 + k by omega]
      simp only [List.append_assoc, bodies]
      congr 2
      congr 1
      exact List.flatMap_congr (fun i _ => (hs i).symm)

/-! ## Spines -/

/-- The offset of the `j`-th shape of a spine. -/
def offs (L : List Shape) (o j : ℕ) : ℕ := o + ((L.take j).map cap).sum

/-- The parent of spine node `j`. -/
def spar (L : List Shape) (p : ℕ × ℕ) (o j : ℕ) : ℕ × ℕ :=
  if j = 0 then p else (offs L o (j - 1), offs L o L.length)

/-- The parent of the `j`-th shape. -/
def tpar (L : List Shape) (p : ℕ × ℕ) (o j : ℕ) : ℕ × ℕ :=
  if j + 1 < L.length then (offs L o j, offs L o L.length) else spar L p o j

/-- Spine node `j`, if any, and the `j`-th shape. -/
def spineStep (L : List Shape) (p : ℕ × ℕ) (o j : ℕ) : List FB :=
  (if j + 1 < L.length then
    locals (spar L p o j) (offs L o j) (offs L o (j + 1)) (offs L o L.length) else []) ++
  bodies (L.getD j .leaf) (tpar L p o j) (offs L o j)

def spineB (L : List Shape) (p : ℕ × ℕ) (o : ℕ) : List FB :=
  (List.range L.length).flatMap (spineStep L p o)

theorem offs_zero (L : List Shape) (o : ℕ) : offs L o 0 = o := by simp [offs]

theorem offs_succ (s : Shape) (L : List Shape) (o j : ℕ) :
    offs (s :: L) o (j + 1) = offs L (o + s.cap) j := by
  simp [offs, Nat.add_assoc]

theorem spine_cap' : ∀ (s : Shape) (L : List Shape),
    (spine (s :: L)).cap = ((s :: L).map cap).sum
  | s, [] => by simp [spine]
  | s, r :: L => by
      show (Shape.fork s (spine (r :: L))).cap = _
      rw [cap, spine_cap' r L]
      simp

theorem offs_length (s : Shape) (L : List Shape) (o : ℕ) :
    offs (s :: L) o (s :: L).length = o + (spine (s :: L)).cap := by
  rw [spine_cap', offs, List.take_length]

theorem bodies_spine : ∀ (s : Shape) (L : List Shape) (p : ℕ × ℕ) (o : ℕ),
    bodies (spine (s :: L)) p o = spineB (s :: L) p o
  | s, [], p, o => by
      simp [spine, spineB, spineStep, tpar, spar, offs_zero]
  | s, r :: L, p, o => by
      have ih := bodies_spine r L (o, o + s.cap + (spine (r :: L)).cap) (o + s.cap)
      have hT : offs (s :: r :: L) o (s :: r :: L).length = o + s.cap + (spine (r :: L)).cap := by
        rw [offs_length]; show o + (s.cap + _) = _; omega
      have hT' : offs (r :: L) (o + s.cap) (r :: L).length =
          o + s.cap + (spine (r :: L)).cap := offs_length r L _
      have hT2 : offs (s :: r :: L) o (L.length + 1 + 1) = o + s.cap + (spine (r :: L)).cap := hT
      have h1 : 0 + 1 < (s :: r :: L).length := by simp
      have h0 : spineStep (s :: r :: L) p o 0 =
          locals p o (o + s.cap) (o + s.cap + (spine (r :: L)).cap) ++
            bodies s (o, o + s.cap + (spine (r :: L)).cap) o := by
        simp only [spineStep, spar, tpar, if_pos h1, ↓reduceIte, hT, offs_succ, offs_zero,
          List.getD_cons_zero]
      have e1 : ∀ j, spar (s :: r :: L) p o (j + 1) =
          spar (r :: L) (o, o + s.cap + (spine (r :: L)).cap) (o + s.cap) j := by
        intro j
        rcases j with _ | j
        · simp [spar, hT2, offs_zero]
        · simp only [spar, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, hT, hT',
            offs_succ]
      have e2 : ∀ j, tpar (s :: r :: L) p o (j + 1) =
          tpar (r :: L) (o, o + s.cap + (spine (r :: L)).cap) (o + s.cap) j := by
        intro j
        by_cases hj : j + 1 < (r :: L).length
        · have hj' : j + 1 + 1 < (s :: r :: L).length := by
            simp only [List.length_cons] at hj ⊢; omega
          simp only [tpar, if_pos hj, if_pos hj', hT, hT', offs_succ]
        · have hj' : ¬ j + 1 + 1 < (s :: r :: L).length := by
            simp only [List.length_cons] at hj ⊢; omega
          simp only [tpar, if_neg hj, if_neg hj', e1]
      have hs : ∀ j, spineStep (s :: r :: L) p o (j + 1) =
          spineStep (r :: L) (o, o + s.cap + (spine (r :: L)).cap) (o + s.cap) j := by
        intro j
        by_cases hj : j + 1 < (r :: L).length
        · have hj' : j + 1 + 1 < (s :: r :: L).length := by
            simp only [List.length_cons] at hj ⊢; omega
          simp only [spineStep, if_pos hj, if_pos hj', e1, e2, List.getD_cons_succ, hT, hT',
            offs_succ]
        · have hj' : ¬ j + 1 + 1 < (s :: r :: L).length := by
            simp only [List.length_cons] at hj ⊢; omega
          simp only [spineStep, if_neg hj, if_neg hj', e2, List.getD_cons_succ, offs_succ]
      show bodies (Shape.fork s (spine (r :: L))) p o = _
      rw [bodies, ih]
      conv_rhs => rw [spineB, show (s :: r :: L).length = (r :: L).length + 1 from rfl,
        List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      rw [h0, spineB]
      simp only [List.append_assoc]
      congr 2
      exact List.flatMap_congr (fun j _ => (hs j).symm)

end Lax334601Proofs.CW7.Flat
