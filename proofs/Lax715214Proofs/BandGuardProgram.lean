import Lax715214Proofs.BandContents

namespace Lax715214Proofs.Band.Poly

open Lax528502Proofs WordPrograms WordEnumeration WordLogic SatMarks
open scoped Classical

variable {X : Type} {src : X → Tape} {ts : X → List Tag} {c : Cells ts}

abbrev Groups (ts : X → List Tag) := (x : X) → Group (board (ts x)).total
abbrev GroupVal (src : X → Tape) {ts : X → List Tag} (g : Groups ts) :=
  Scalar src (fun x => (g x).val)

variable {g h : Groups ts}

theorem cycle_val (input : Input src ts) :
    Scalar src (fun x => 24000*(board (ts x)).total) := mul (literal _ 24000) (total input).scalar

theorem rail_val (input : Input src ts) (hc : Address src c) (b : Bool) :
    Scalar src (fun x => railNo (c x,b)) :=
  scalar_cases (const_pred src (b = true))
    (sub (sub (mul (literal _ 2) (total input).scalar) (literal _ 1)) hc) hc

theorem group_val (input : Input src ts) (hc : Address src c) (b : Bool) (k : ℕ) :
    GroupVal src (ts := ts) (fun x => groupAt (c x,b) k) := by
  simp only [GroupVal,groupAt,ZMod.val_natCast]
  exact remainder (add (mul (rail_val input hc b) (literal _ 12000)) (literal _ k)) (cycle_val input)

theorem group_eq (hg : GroupVal src g) (hh : GroupVal src h) :
    Predicate src (fun x => g x = h x) :=
  propCongr (WordLogic.eq hg hh) (fun _ => (ZMod.val_injective _).eq_iff)

theorem translated (input : Input src ts) (hg : GroupVal src g) (k : ℕ) :
    GroupVal src (ts := ts) (fun x => g x + k) := by
  simp only [GroupVal,ZMod.val_add,ZMod.val_natCast]
  exact remainder (add hg (remainder (literal _ k) (cycle_val input))) (cycle_val input)

theorem seed_group (input : Input src ts) (b : Bool) :
    GroupVal src (ts := ts) (fun x => seedGroup (board (ts x)).total b) := by
  simp only [GroupVal,seed_val]
  exact add (sub (mul (total input).scalar (literal _ 12000)) (literal _ 1)) (literal _ b.toNat)

theorem seed_test (input : Input src ts) (hg : GroupVal src g) (i : Ix) :
    Predicate src (fun x => Seed (g x,i)) :=
  WordLogic.and (finite_test (fun x b => g x = seedGroup (board (ts x)).total b)
    (fun b => group_eq hg (seed_group input b))) (const_pred src (i = 0))

theorem guard_test (input : Input src ts) (hg : GroupVal src g) (hh : GroupVal src h)
    (i j : Ix) (b d : Bool) :
    Predicate src (fun x => guardEdge ((g x,i),b) ((h x,j),d)) := by
  have adj (k : ℕ) := WordLogic.or (group_eq (translated input hg k) hh)
    (group_eq (translated input hh k) hg)
  have succ : Predicate src (fun x => successive (g x) (h x)) := by
    simpa only [successive,Nat.cast_one] using adj 1
  have slow : Predicate src (fun x => solid (g x) (h x)) := by
    simpa only [solid,Nat.cast_ofNat] using WordLogic.or (group_eq hg hh) (adj 4)
  have diff : Predicate src (fun x => (g x,i) ≠ (h x,j)) := by
    simp only [ne_eq,Prod.mk.injEq]
    exact WordLogic.neg (WordLogic.and (group_eq hg hh) (const_pred _ _))
  have pair := WordLogic.and succ (WordLogic.neg (WordLogic.and (seed_test input hg i)
    (seed_test input hh j)))
  exact WordLogic.or (WordLogic.and pair (const_pred src (dot i j + digit b = digit d)))
    (WordLogic.and diff (WordLogic.and slow (const_pred src (dot i j = 0))))

end Lax715214Proofs.Band.Poly
