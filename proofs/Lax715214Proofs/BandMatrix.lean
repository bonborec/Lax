import Lax715214Proofs.BandEdgeProgram

namespace Lax715214Proofs.Band.Poly

open Lax528502Proofs WordPrograms WordEnumeration WordLogic SatMarks
open scoped Classical

variable {X : Type} {src : X → Tape} {ts : X → List Tag} {a z : X → ℕ} {c d : Cells ts}

def pairAt (ts : List Tag) (a z : ℕ) (c d : Cell (board ts).total) (b e : Bool) (k l : Kind) :=
  (number (board ts).cols (atRail (c,b) k)).val = a ∧
  (number (board ts).cols (atRail (d,e) l)).val = z ∧
  Edge (board ts).spec (atRail (c,b) k) (atRail (d,e) l)

def adjacent (ts : List Tag) (a z : ℕ) :=
  ∃ c d b e k l, pairAt ts a z c d b e k l

theorem pair_test (input : Input src ts) (ha : Scalar src a) (hz : Scalar src z)
    (hc : Address src c) (hd : Address src d) :
    Predicate src (fun x => ∃ b e k l, pairAt (ts x) (a x) (z x) (c x) (d x) b e k l) := by
  refine finite_test _ fun b => finite_test _ fun e => finite_test _ fun k => finite_test _ fun l => ?_
  exact WordLogic.and (WordLogic.eq (number_val input hc b k) ha)
    (WordLogic.and (WordLogic.eq (number_val input hd e l) hz) (edge_test input hc hd b e k l))

theorem second_test (input : Input src ts) (ha : Scalar src a) (hz : Scalar src z)
    (hc : Address src c) :
    Predicate src (fun x => ∃ d b e k l, pairAt (ts x) (a x) (z x) (c x) d b e k l) := by
  let n (x : X) := (board (ts x)).total
  refine someIndex n (fun x d => ∃ b e k l, pairAt (ts x) (a x) (z x) (c x) d b e k l)
    (total input) ?_
  exact pair_test (src := indexed src n) (ts := fun t => ts t.1) (c := fun t => c t.1) (d := fun t => t.2)
    (WordEnumeration.lift n input) (WordEnumeration.lift n ha) (WordEnumeration.lift n hz)
    (WordEnumeration.lift n hc) (index n)

theorem adj_test (input : Input src ts) (ha : Scalar src a) (hz : Scalar src z) :
    Predicate src (fun x => adjacent (ts x) (a x) (z x)) := by
  let n (x : X) := (board (ts x)).total
  refine someIndex n (fun x c => ∃ d b e k l, pairAt (ts x) (a x) (z x) c d b e k l)
    (total input) ?_
  exact second_test (src := indexed src n) (ts := fun t => ts t.1) (c := fun t => t.2)
    (WordEnumeration.lift n input) (WordEnumeration.lift n ha) (WordEnumeration.lift n hz) (index n)

theorem adjacent_iff (ts : List Tag) (i j : Fin (order (board ts).total)) :
    adjacent ts i.val j.val ↔ (instanceGraph ts).Adj i j := by
  let num := number (N := (board ts).total) (board ts).cols
  change _ ↔ Edge (board ts).spec (num.symm i) (num.symm j)
  constructor
  · rintro ⟨c,d,b,e,k,l,h,u,v⟩
    rw [← show num (atRail (c,b) k) = i from Fin.ext h,
      ← show num (atRail (d,e) l) = j from Fin.ext u,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact v
  · obtain ⟨v,rfl⟩ := num.surjective i
    obtain ⟨w,rfl⟩ := num.surjective j
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    intro h
    refine ⟨(rail v).1,(rail w).1,(rail v).2,(rail w).2,kind v,kind w,?_⟩
    simp only [pairAt,Prod.mk.eta,at_rail]
    exact ⟨rfl,rfl,h⟩

noncomputable def entry (ts : List Tag) (u : ℕ) :=
  let n := order (board ts).total
  RuleMachine.truth (adjacent ts (u/n) (u%n))

theorem exact_output (ts : List Tag) :
    let n := order (board ts).total
    n :: (List.ofFn (fun j : Fin (n*n) => entry ts j.val)) = output ts := by
  intro n
  unfold output Lax528502.ContractionInput.graph Lax528502.ContractionInput.matrix
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have pos : 0 < n := Nat.zero_lt_of_lt j.isLt
  have div : (i.val*n + j.val) / n = i.val := by
    rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  have mod : (i.val*n + j.val) % n = j.val := by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  simp only [entry,← show n = order (board ts).total from rfl,div,mod,adjacent_iff,
    Equiv.refl_apply,RuleMachine.truth]
  congr 1

theorem output_poly (input : Input src ts) : Realizes src (fun x => output (ts x)) := by
  let n (x : X) := order (board (ts x)).total
  let m (x : X) := n x * n x
  have hn := order_size input
  have hm : Number src m := hn.mul hn
  have h : Scalar (indexed src m) (fun t => n t.1) := WordEnumeration.lift m hn.scalar
  have body : Scalar (indexed src m) (fun t => entry (ts t.1) t.2.val) :=
    adj_test (src := indexed src m) (ts := fun t => ts t.1) (WordEnumeration.lift m input)
      (div (index m) h) (remainder (index m) h)
  exact (hn.scalar.append (arrayFin m (fun x j => entry (ts x) j.val) hm body)).congr
    (fun x => exact_output (ts x))

end Lax715214Proofs.Band.Poly
