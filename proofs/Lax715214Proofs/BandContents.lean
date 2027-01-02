import Lax715214Proofs.BandValues

namespace Lax715214Proofs.Band.Poly

open Lax528502Proofs WordPrograms WordEnumeration WordLogic SatMarks SatOccurrences
open BandwidthBudget
open scoped Classical

variable {X : Type} {src : X → Tape} {ts : X → List Tag}

abbrev Cells (ts : X → List Tag) := (x : X) → Cell (board (ts x)).total
abbrev Address (src : X → Tape) {ts : X → List Tag} (c : Cells ts) :=
  Scalar src (fun x => (c x).val)

variable {c d : Cells ts}

theorem layer_val (hc : Address src c) (k : Fin 4) :
    Scalar src (fun x => (layer (c x) k).val) :=
  add (mul hc (literal _ 4)) (literal _ k.val)

theorem contents_value (input : Input src ts) (hc : Address src c) (k : Fin 4) :
    Value src (fun x => (board (ts x)).contents (c x) k) := by
  let B (x : X) := board (ts x)
  let a (x : X) := (c x).val / (B x).cols - 1
  let b (x : X) := (c x).val % (B x).cols
  have row := div hc (cols input).scalar
  have ha : Scalar src a := sub row (literal _ 1)
  have hb : Scalar src b := remainder hc (cols input).scalar
  have active : Predicate src (fun x => (B x).Active (c x)) :=
    WordLogic.and (WordPrograms.compare (literal _ 0) row) (WordLogic.le row (rows input).scalar)
  have down := decide_value (WordPrograms.compare (add ha (literal _ 1)) (rows input).scalar)
  have left := decide_value (WordPrograms.compare (literal _ 0) hb)
  have last := decide_value (WordLogic.eq (add hb (literal _ 1)) (cols input).scalar)
  have pat : Value src (fun x => (B x).rowPattern (a x) (b x) k) := by
    refine down.apply (fun x u => pattern k u (decide (0 < b x))
      (decide (b x+1 = (B x).cols)) ((B x).sign (a x) (b x))) (fun u => ?_)
    refine left.apply (fun x v => pattern k u v
      (decide (b x+1 = (B x).cols)) ((B x).sign (a x) (b x))) (fun v => ?_)
    refine last.apply (fun x t => pattern k u v t ((B x).sign (a x) (b x))) (fun t => ?_)
    exact (sign_value input ha hb).apply (fun _ s => pattern k u v t s) (fun s => constant _ _)
  exact choose_value active pat (constant _ ∅)

theorem index_val (input : Input src ts) (hc : Address src c) (r : Role) :
    Scalar src (fun x => (board (ts x)).index (c x) r) := by
  cases r
  · exact hc
  · exact WordPrograms.min (add hc (cols input).scalar) (sub (total input).scalar (literal _ 1))
  · exact hc
  · exact sub hc (literal _ 1)

theorem test_edge (input : Input src ts) (hc : Address src c) (hd : Address src d)
    (k : Fin 4) (p : Point) (b e f : Bool) (v : Option Bool) :
    Predicate src (fun x => testEdge (board (ts x)).spec ((layer (c x) k,p),b) (((d x,e),f),v)) := by
  simp only [Board.test_edge]
  refine finite_test _ (fun l => ?_)
  have mem := (contents_value input hc k).inspect (fun _ s => l ∈ s) (fun _ => const_pred _ _)
  simp only [designates,Board.literal,Board.name,Prod.mk.injEq,Fin.ext_iff]
  exact WordLogic.and mem (WordLogic.and (const_pred _ _)
    (WordLogic.and (WordLogic.and (WordLogic.and (WordLogic.eq hd (index_val input hc l.1))
      (const_pred _ _)) (const_pred _ _)) (const_pred _ _)))

theorem last_test (input : Input src ts) (hc : Address src c) (k : Fin 4) :
    Predicate src (fun x => (layer (c x) k).val+1 = (board (ts x)).total*4) :=
  WordLogic.eq (add (layer_val hc k) (literal _ 1)) (mul (total input).scalar (literal _ 4))

theorem terminal_test (input : Input src ts) (hc : Address src c) (k : Fin 4) (p : Point) :
    Predicate src (fun x => (layer (c x) k,p) = terminal (board (ts x)).total) := by
  refine propCongr (WordLogic.and (last_test input hc k) (const_pred src (p = 0))) ?_
  intro x
  have := last_val (N := (board (ts x)).total)
  simp only [terminal,Prod.mk.injEq,Fin.ext_iff]
  exact and_congr (by omega) Iff.rfl

theorem quota_val (input : Input src ts) (hc : Address src c) (k : Fin 4) (p : Point) (b : Bool) :
    Scalar src (fun x => quota (board (ts x)).spec ((layer (c x) k,p),b)) := by
  have start := WordLogic.eq (layer_val hc k) (literal _ 0)
  have pre := scalar_cases start (literal _ 0) (literal _ trackDegree)
  have post := scalar_cases (last_test input hc k) (literal _ 0) (literal _ trackDegree)
  have cost := (contents_value input hc k).lookup (fun s => clauseCost s.card)
  have size := sub (literal _ threshold) (add (add pre (mul (literal _ 2) post)) cost)
  simp only [quota,pads,Board.clause_card]
  exact div (add size (literal _ b.toNat)) (literal _ 2)

end Lax715214Proofs.Band.Poly
