import Lax715214Proofs.BandGuard
import Mathlib.Data.Fintype.EquivFin

namespace Lax715214Proofs.Band

open Finset
open scoped Classical

variable {N : ℕ}

set_option genSizeOfSpec false in
inductive Owner (N : ℕ) where
  | single (s : Signal N)
  | shared (p : Pos N)
  | choice (t : Triple N)
  deriving DecidableEq

noncomputable def pointNo : Point ≃ Fin 169 := Fintype.equivFinOfCardEq points
noncomputable def ixNo : Ix ≃ Fin 4096 := Fintype.equivFinOfCardEq indices
noncomputable def localPos (p : Pos N) : ℕ :=
  (localLayer p.1).val * 169 + (pointNo p.2).val

theorem localPos_lt (p : Pos N) : localPos p < 676 := by
  unfold localPos; omega

theorem same_pos {p q : Pos N} (c : cell p.1 = cell q.1) (e : localPos p = localPos q) : p = q := by
  unfold localPos at e
  have l : localLayer p.1 = localLayer q.1 := Fin.ext (by omega)
  exact Prod.ext (by rw [← layer_cell p.1,← layer_cell q.1,c,l]) (pointNo.injective (Fin.ext (by omega)))

def optionOff : Option Bool → ℕ
  | none => 0
  | some false => 32
  | some true => 48

def optionLen : Option Bool → ℕ
  | none => 32
  | some _ => 16

theorem option_bound (a : Option Bool) : optionOff a + optionLen a ≤ 64 := by
  rcases a with _|(_|_) <;> decide

theorem option_sep {a b : Option Bool} {i j : ℕ} (hi : i < optionLen a)
    (hj : j < optionLen b) (e : optionOff a + i = optionOff b + j) : a = b := by
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;> simp [optionOff,optionLen] at * <;> omega

def home : Owner N → Rail N
  | .single s => location s.1.1 s.2
  | .shared p => location p.1 false
  | .choice t => t.1.1

noncomputable def start : Owner N → ℕ
  | .single s => 1 + 17 * localPos s.1
  | .shared p => 1 + 17 * localPos p + 16
  | .choice t => 11493 + 64 * t.1.2.toNat + optionOff t.2

def span : Owner N → ℕ
  | .single _ => 16
  | .shared _ => 1
  | .choice t => optionLen t.2

theorem start_bound (o : Owner N) : 1 ≤ start o ∧ start o + span o ≤ 11999 := by
  cases o with
  | single s => have := localPos_lt s.1; simp only [start,span]; omega
  | shared p => have := localPos_lt p; simp only [start,span]; omega
  | choice t =>
    have := option_bound t.2
    have := t.1.2.toNat_le
    simp only [start,span]
    omega

theorem owner_sep {o q : Owner N} {i j : ℕ} (hi : i < span o) (hj : j < span q)
    (h : home o = home q) (e : start o+i = start q+j) : o = q := by
  cases o with
  | single s =>
    have := localPos_lt s.1
    cases q with
    | single t =>
      simp only [home,location,Prod.mk.injEq,span,start] at *
      exact congrArg Owner.single (Prod.ext (same_pos h.1 (by omega)) h.2)
    | shared p => simp only [start,span] at *; omega
    | choice t => simp only [start,span] at *; omega
  | shared p =>
    have := localPos_lt p
    cases q with
    | single t => simp only [start,span] at *; omega
    | shared q =>
      simp only [home,location,Prod.mk.injEq,span,start] at *
      exact congrArg Owner.shared (same_pos h.1 (by omega))
    | choice t => simp only [start,span] at *; omega
  | choice s =>
    have := option_bound s.2
    cases q with
    | single t => have := localPos_lt t.1; simp only [start,span] at *; omega
    | shared p => have := localPos_lt p; simp only [start,span] at *; omega
    | choice t =>
      have := option_bound t.2
      simp only [start,span,home] at *
      have b : s.1.2 = t.1.2 := by
        cases a : s.1.2 <;> cases b : t.1.2 <;> simp [a,b] at e ⊢ <;> omega
      rw [b] at e
      exact congrArg Owner.choice (Prod.ext (Prod.ext h b) (option_sep hi hj (by omega)))

variable [NeZero N]
def amount (D : Spec N) : Owner N → ℕ
  | .single s => quota D s
  | .shared p => if p.1.val = 0 then 26 else 0
  | .choice t => 512 * optionLen t.2

def bonus : Owner N → ℕ
  | .single s => if s.1 = terminal N then 2 else 0
  | _ => 0

def count (D : Spec N) (o : Owner N) := amount D o - bonus o

theorem count_bound (D : Spec N) (o : Owner N) :
    count D o ≤ span o * 512 ∧ count D o + bonus o = amount D o := by
  cases o with
  | single s =>
    have := quota_size D s
    simp only [count,span,amount,bonus]
    split <;> omega
  | shared p => simp only [count,span,amount,bonus]; split <;> omega
  | choice t => simp [count,span,amount,bonus,Nat.mul_comm]

end Lax715214Proofs.Band
