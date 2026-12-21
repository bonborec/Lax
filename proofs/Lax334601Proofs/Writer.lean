import Lax334601Proofs.Adjacency
import Lax334601Proofs.Rows

namespace Lax334601Proofs.Machine
open Lax334601.ThreePartition Lax334601.CliqueWidth17Hard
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

theorem print_entry {p : α → Prop} (hp : Test X p) (hi : Calc X f) :
    Print X (fun b => entry (p b) (f b)) := by
  classical
  exact Print.mask (u := fun b => [f b]) hp ((hi.lift (on_subset X p)).emit)

theorem Input.row (ha : Input X a) {v} (hv : KnownName X v) :
    Print X (fun b => CSR.row (Reduction.output (a b)) (Reduction.adjacent (a b)) (v b)) := by
  apply ha.output.print (fun b y j => entry (Reduction.adjacent (a b) (v b) y) j)
  intro β Y π e w j hw hj _
  exact print_entry ((ha.lift e).adjacent (hv.lift e) hw) hj

theorem stream_ignore {V : Type} (l : List V) (f : V → List ℕ) :
    stream l (fun v _ => f v) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [stream_cons,ih]

theorem Input.targets (ha : Input X a) :
    Print X (fun b => CSR.targets (Reduction.output (a b)) (Reduction.adjacent (a b))) := by
  refine (ha.output.print (fun b v _ =>
    CSR.row (Reduction.output (a b)) (Reduction.adjacent (a b)) v) ?_).congr
    (fun _ => stream_ignore _ _)
  intro β Y π e w j hw _ _
  exact (ha.lift e).row hw

theorem Input.offsets (ha : Input X a) :
    Print X (fun b => CSR.offsets (Reduction.output (a b)) (Reduction.adjacent (a b))) := by
  have n := ha.output.length.add (Calc.const X 1)
  let d b := CSR.cut (Reduction.output (a b)) (Reduction.adjacent (a b))
  have hk : Print X (fun b => prints (fun i => [d b i]) ((Reduction.output (a b)).length+1)) := by
    apply Print.loop n (fun b i => [d b i])
    intro β Y π e i hi _
    exact ((ha.lift e).cut hi).emit
  apply hk.congr
  intro b
  have aux (l : List ℕ) : l.flatMap (fun i => [d b i]) = l.map (d b) := by
    induction l <;> simp_all only [List.flatMap_cons,List.map_cons,List.singleton_append,
      List.flatMap_nil,List.map_nil]
  exact aux _

theorem Input.write (ha : Input X a) : Print X (fun b => result (a b)) := by
  have n := ha.output.length
  have m := (ha.cut n).div (Calc.const X 2)
  exact (n.emit.append m.emit).append (ha.offsets.append ha.targets)

open Lax808846.Ram Lax808846.RamComputes

theorem polynomial :
    ∃ (p : Program) (c d : ℕ), 0 < c ∧ ∀ A w, c * ((unary A).length+1)^d ≤ 2^w →
      ComputesInTime w p {unary A} (fun _ => result A) (fun x => c * (x.length+1)^d) := by
  have ha : Input (Context.root unary input_bits) id := fun _ => rfl
  exact finish ha.write

end
end Lax334601Proofs.Machine
