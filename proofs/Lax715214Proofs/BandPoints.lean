import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

namespace Lax715214Proofs.Band

abbrev K := ZMod 13
abbrev Point := K × K

private instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

@[simp] theorem points : Fintype.card Point = 169 := by
  rw [Fintype.card_prod,ZMod.card]

def arc (u v : Point) : Prop := v.2 - u.2 = (v.1-u.1)^2

theorem arc_neg {u v : Point} (h : arc u v) : arc (-v) (-u) := by
  change -u.2 - -v.2 = (-u.1 - -v.1)^2
  rw [neg_sub_neg,neg_sub_neg]
  exact h

theorem arc_eq {u v w : Point} (h : arc u v) (g : arc u w) (e : v.1 = w.1) : v = w := by
  unfold arc at h g
  rw [e] at h
  exact Prod.ext e (sub_left_inj.mp (h.trans g.symm))

theorem common_out {u v x y : Point} (ne : u ≠ v)
    (a : arc u x) (b : arc v x) (c : arc u y) (d : arc v y) : x = y := by
  apply arc_eq a c
  have two : (2 : K) ≠ 0 := by decide
  unfold arc at *
  have nz : u.1 - v.1 ≠ 0 := by
    intro e
    have e' := sub_eq_zero.mp e
    rw [e'] at a
    exact ne (Prod.ext e' (sub_right_inj.mp (a.trans b.symm)))
  have eq : 2 * (u.1-v.1) * (x.1-y.1) = 0 := by
    linear_combination a - b - c + d
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero two nz))

theorem common_in {u v x y : Point} (ne : u ≠ v)
    (a : arc x u) (b : arc x v) (c : arc y u) (d : arc y v) : x = y :=
  neg_injective (common_out (fun e => ne (neg_injective e))
    (arc_neg a) (arc_neg b) (arc_neg c) (arc_neg d))

theorem middle_sum {u v x y : Point} (ne : x ≠ y)
    (a : arc u x) (b : arc x v) (c : arc u y) (d : arc y v) :
    x.1 + y.1 = u.1 + v.1 := by
  have two : (2 : K) ≠ 0 := by decide
  have nz : x.1 - y.1 ≠ 0 := fun h => ne (arc_eq a c (sub_eq_zero.mp h))
  unfold arc at *
  have eq : 2 * (x.1-y.1) * (x.1+y.1-(u.1+v.1)) = 0 := by
    linear_combination -a - b + c + d
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (mul_ne_zero two nz))

end Lax715214Proofs.Band
