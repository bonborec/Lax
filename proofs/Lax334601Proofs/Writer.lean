import Lax334601Proofs.Adjacency
import Lax334601Proofs.Rows

namespace Lax334601Proofs.Machine
open Lax334601Proofs.Indexing
variable {α β γ : Type} {X : Context α} {Y : Context β} {Z : Context γ}
  {a : α → Instance} {f g : α → ℕ} {π : β → α}
open Body Vertex Role Reduction Atom
attribute [local irreducible] Reduction.output
open CSR

noncomputable section

def result (A : Instance) := CSR.encode (output A) (adjacent A)

theorem Input.rowLength (ha : Input X a) {v} (hv : KnownName X v) :
    Calc X (fun b => (row (Reduction.output (a b)) (Reduction.adjacent (a b)) (v b)).length) := by
  refine (ha.output.sum (fun b y _ => flag (Reduction.adjacent (a b) (v b) y)) ?_).congr
    (fun _ => (row_length _ _ _).symm)
  intro β Y π e w i hw _ _
  exact (ha.lift e).adjacent (hv.lift e) hw

theorem Input.cut (ha : Input X a) (hi : Calc X f) :
    Calc X (fun b => CSR.cut (Reduction.output (a b)) (Reduction.adjacent (a b)) (f b)) := by
  refine (ha.output.sum (fun b y j => if j < f b then
    (row (Reduction.output (a b)) (Reduction.adjacent (a b)) y).length else 0) ?_).congr
    (fun _ => (start_tally _ _ _).symm)
  intro β Y π e w j hw hj _
  exact (hj.lt (hi.lift e)).ite ((ha.lift e).rowLength hw) (Calc.const Y 0)

theorem Calc.emitUnary (h : Calc X f) : Print X (fun b => Machine.encode [f b]) := by
  have t := Print.loop h (fun _ _ => [1]) (fun _ _ _ _ => (Calc.const _ 1).emit)
  apply (t.append (Calc.const X 0).emit).congr
  intro b
  have aux (n : ℕ) : prints (fun _ => [1]) n = List.replicate n 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold prints at *
      rw [List.range_succ,List.flatMap_append,ih]
      simp [List.replicate_succ']
  simp [aux,Machine.encode]

theorem print_entry {p : α → Prop} (hp : Test X p) (hi : Calc X f) :
    Print X (fun b => Machine.encode (entry (p b) (f b))) := by
  classical
  apply (Print.mask (u := fun b => Machine.encode [f b]) hp
    ((hi.lift (on_subset X p)).emitUnary)).congr
  intro b
  by_cases h : p b <;> simp [h,entry,Machine.encode]

theorem Input.row (ha : Input X a) {v} (hv : KnownName X v) :
    Print X (fun b => Machine.encode
      (CSR.row (Reduction.output (a b)) (Reduction.adjacent (a b)) (v b))) := by
  refine (ha.output.print (fun b y j => Machine.encode
    (entry (Reduction.adjacent (a b) (v b) y) j)) ?_).congr ?_
  · intro β Y π e w j hw hj _
    exact print_entry ((ha.lift e).adjacent (hv.lift e) hw) hj
  · intro b
    simp [Machine.encode,CSR.row,stream,List.flatMap_assoc]

theorem stream_ignore {V : Type} (l : List V) (f : V → List ℕ) :
    stream l (fun v _ => f v) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [stream_cons,ih]

theorem Input.targets (ha : Input X a) :
    Print X (fun b => Machine.encode
      (CSR.targets (Reduction.output (a b)) (Reduction.adjacent (a b)))) := by
  refine (ha.output.print (fun b v _ => Machine.encode
    (CSR.row (Reduction.output (a b)) (Reduction.adjacent (a b)) v)) ?_).congr ?_
  · intro β Y π e w j hw _ _
    exact (ha.lift e).row hw
  · intro b
    rw [stream_ignore]
    simp [Machine.encode,CSR.targets,List.flatMap_assoc]

theorem Input.offsets (ha : Input X a) :
    Print X (fun b => Machine.encode
      (CSR.offsets (Reduction.output (a b)) (Reduction.adjacent (a b)))) := by
  have n := ha.output.length.add (Calc.const X 1)
  let d b := CSR.cut (Reduction.output (a b)) (Reduction.adjacent (a b))
  refine (Print.loop n (fun b i => Machine.encode [d b i]) ?_).congr ?_
  · intro β Y π e i hi _
    exact ((ha.lift e).cut hi).emitUnary
  · intro b
    simp [prints,Machine.encode,CSR.offsets,List.flatMap_map,d]

theorem Input.write (ha : Input X a) : Print X (fun b => Machine.encode (result (a b))) := by
  have n := ha.output.length
  have m := (ha.cut n).div (Calc.const X 2)
  apply ((n.emitUnary.append m.emitUnary).append (ha.offsets.append ha.targets)).congr
  intro b
  simp [Machine.encode,result,CSR.encode]

open Lax808846.Ram Lax808846.RamComputes

theorem polynomial :
    ∃ (p : Program) (c d : ℕ), 0 < c ∧ ∀ A w, c * ((unary A).length+1)^d ≤ 2^w →
      ∃ t ≤ c * ((unary A).length+1)^d,
        RunsTo w p ((unary A).length :: unary A) (Machine.encode (result A)) t := by
  have ha : Input (Context.root unary input_bits) id := fun _ => rfl
  exact finish ha.write

end
end Lax334601Proofs.Machine
