import Lax715214Proofs.BandPrograms
import Lax715214Proofs.BandReduction

namespace Lax715214Proofs.Band.Poly

open Lax528502Proofs WordPrograms WordEnumeration WordLogic SatMarks SatOccurrences
open scoped Classical

variable {X A B : Type} {src : X → Tape} {v : X → A} {w : X → B}

/-- A fixed finite set of alternatives can be built into one program. -/
def Value (src : X → Tape) (v : X → A) := ∀ a, Predicate src (fun x => v x = a)

theorem constant (src : X → Tape) (a : A) : Value src (fun _ => a) :=
  fun _ => const_pred _ _

theorem decide_value {p : X → Prop} [DecidablePred p] (h : Predicate src p) :
    Value src (fun x => decide (p x)) := by
  intro b
  cases b
  · exact propCongr (WordLogic.neg h) (fun _ => by simp)
  · exact propCongr h (fun _ => by simp)

theorem choose_value {p : X → Prop} [DecidablePred p] {v w : X → A} (h : Predicate src p)
    (hv : Value src v) (hw : Value src w) : Value src (fun x => if p x then v x else w x) := by
  intro a
  refine propCongr (WordLogic.or (WordLogic.and h (hv a)) (WordLogic.and (WordLogic.neg h) (hw a))) ?_
  intro x
  by_cases e : p x <;> simp [e]

theorem Value.inspect [Fintype A] (h : Value src v) (f : X → A → Prop)
    (g : ∀ a, Predicate src (fun x => f x a)) : Predicate src (fun x => f x (v x)) := by
  refine propCongr (finite_test (fun x a => v x = a ∧ f x a) (fun a => WordLogic.and (h a) (g a))) ?_
  intro x
  simp

theorem Value.apply [Fintype A] (h : Value src v) (f : X → A → B)
    (g : ∀ a, Value src (fun x => f x a)) : Value src (fun x => f x (v x)) :=
  fun b => h.inspect (fun x a => f x a = b) (fun a => g a b)

theorem Value.lookup [Fintype A] (h : Value src v) (f : A → ℕ) :
    Scalar src (fun x => f (v x)) := by
  have aux (s : Finset A) : Scalar src (fun x => if v x ∈ s then f (v x) else 0) := by
    induction s using Finset.induction_on with
    | empty => simpa using literal src 0
    | @insert a s _ ih =>
      apply scalar_eq (scalar_cases (h a) (literal src (f a)) ih)
      intro x
      by_cases e : v x = a <;> simp [e]
  simpa using aux Finset.univ

variable {ts : X → List Tag} {a b : X → ℕ}

abbrev Input (src : X → Tape) (ts : X → List Tag) := Realizes src (fun x => native (ts x))

theorem rows (input : Input src ts) : Number src (fun x => slots (ts x)) := by
  have h := Number.length input
  refine Number.add (h.bound ?_ ?_) (Number.const _ 1)
  · exact scalar_eq (div h.scalar (literal src 2)) (fun x => by rw [native_length]; omega)
  · intro x
    rw [native_length]
    omega

theorem cols (input : Input src ts) : Number src (fun x => (board (ts x)).cols) :=
  (rows input).add (Number.const _ 1)

theorem total (input : Input src ts) : Number src (fun x => (board (ts x)).total) :=
  ((rows input).add (Number.const _ 2)).mul (cols input)

theorem order_size (input : Input src ts) : Number src (fun x => order (board (ts x)).total) :=
  ((Number.const _ 2).mul (total input)).mul (Number.const _ blockSize)

theorem both_test (input : Input src ts) (h : Scalar src a) :
    Predicate src (fun x => both (ts x) (a x)) := by
  let n (x : X) := slots (ts x)
  refine someIndex n (fun x i => occurs (ts x) (a x) i true ∧ occurs (ts x) (a x) i false)
    (rows input) ?_
  have hi : Input (indexed src n) (fun t => ts t.1) := WordEnumeration.lift n input
  have ha : Scalar (indexed src n) (fun t => a t.1) := WordEnumeration.lift n h
  exact WordLogic.and (occurs_test hi ha (index n) true) (occurs_test hi ha (index n) false)

theorem sign_value (input : Input src ts) (h : Scalar src a) (i : Scalar src b) :
    Value src (fun x => sign (ts x) (a x) (b x)) := by
  have test := occurs_test input h (sub i (literal _ 1))
  exact choose_value (WordLogic.eq i (literal _ 0))
    (choose_value (both_test input h) (constant _ (some true)) (constant _ none))
    (choose_value (test true) (constant _ (some true))
      (choose_value (test false) (constant _ (some false)) (constant _ none)))

end Lax715214Proofs.Band.Poly
