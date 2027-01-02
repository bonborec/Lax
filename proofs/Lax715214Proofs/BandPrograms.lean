import Lax528502Proofs.WordLogic
import Lax528502Proofs.SatQueries

namespace Lax715214Proofs.Band.Poly

open Lax528502Proofs WordPrograms WordEnumeration WordLogic CountingTerms SatMarks SatOccurrences
open scoped Classical

variable {X : Type} {src : X → Tape} {a b : X → ℕ} {p q : X → Prop}

theorem scalar_eq (h : Scalar src a) (e : ∀ x, a x = b x) : Scalar src b :=
  h.congr (fun x => congrArg List.singleton (e x))

theorem remainder (h : Scalar src a) (g : Scalar src b) : Scalar src (fun x => a x % b x) := by
  refine scalar_eq (sub h (mul g (div h g))) (fun x => ?_)
  exact Nat.mod_eq_sub_mul_div.symm

theorem scalar_cases (h : Predicate src p) [DecidablePred p] (u : Scalar src a) (v : Scalar src b) :
    Scalar src (fun x => if p x then a x else b x) :=
  scalar_eq (select h u v) (fun x => by split_ifs <;> rfl)

theorem const_pred (src : X → Tape) (p : Prop) : Predicate src (fun _ => p) :=
  literal src (RuleMachine.truth p)

theorem finite_test {A : Type} [Fintype A] (p : X → A → Prop)
    (test : ∀ i, Predicate src (fun x => p x i)) : Predicate src (fun x => ∃ i, p x i) := by
  have aux (s : Finset A) : Predicate src (fun x => ∃ i ∈ s, p x i) := by
    induction s using Finset.induction_on with
    | empty => exact propCongr (const_pred src False) (fun _ => by simp)
    | @insert i s h ih =>
      apply propCongr (WordLogic.or (test i) ih)
      intro x
      simp only [Finset.mem_insert,or_and_right,exists_or,exists_eq_left]
  exact propCongr (aux Finset.univ) (fun _ => by simp)

theorem sum_fin (n : X → ℕ) (v : (x : X) → Fin (n x) → ℕ) (h : Number src n)
    (body : Scalar (indexed src n) (fun t => v t.1 t.2)) :
    Scalar src (fun x => ∑ i, v x i) :=
  scalar_eq (sumWords (arrayFin n v h body)) (fun _ => List.sum_ofFn)

set_option backward.isDefEq.respectTransparency false in
theorem evaluate {k : ℕ} (e : Term k) {xs : X → Tape} {n : X → ℕ} (ρ : X → Fin k → ℕ)
    (input : Realizes src xs) (count : Number src n) (env : ∀ j, Scalar src (fun x => ρ x j)) :
    Scalar src (fun x => e.eval (xs x) (n x) (ρ x)) := by
  induction e generalizing X with
  | lit v => exact literal _ v
  | var j => exact env j
  | length => exact WordPrograms.length input
  | domain => exact count.scalar
  | input e ih => exact WordPrograms.read input (ih ρ input count env)
  | bin op e f he hf => exact binary (he ρ input count env) (hf ρ input count env) op
  | sum e ih =>
    simp only [Term.eval,partialSum,Finset.sum_range]
    refine sum_fin n (fun x i => e.eval (xs x) (n x) (Fin.cases i.val (ρ x))) count ?_
    apply ih (fun t => Fin.cases t.2.val (ρ t.1)) (WordEnumeration.lift n input) (liftNumber n count)
    exact Fin.cases (index n) (fun j => WordEnumeration.lift n (env j))

variable {ts : X → List Tag}

theorem occurs_test (input : Realizes src (fun x => native (ts x))) (h : Scalar src a)
    (i : Scalar src b) (s : Bool) : Predicate src (fun x => occurs (ts x) (a x) (b x) s) := by
  let ρ (x : X) : Fin 2 → ℕ := Fin.cases (a x) (fun _ : Fin 1 => b x)
  let σ : FiniteQueries.Code 2 := fun z =>
    if z = "head" then .var 0 else if z = "index" then .var 1 else .lit s.toNat
  let η (x : X) : FiniteQueries.Val := fun z =>
    if z = "head" then a x else if z = "index" then b x else s.toNat
  have vars : ∀ j, Scalar src (fun x => ρ x j) := Fin.cases h (fun _ => i)
  apply propCongr (WordPrograms.compare (literal _ 0)
    (evaluate (FiniteQueries.compile SatQueries.query σ) ρ input (Number.length input) vars))
  intro x
  refine (FiniteQueries.compile_spec _ _ _ _ (η x) ?_).trans (SatQueries.correct _ _ s rfl)
  intro z
  dsimp only [σ,η]
  split_ifs <;> rfl

end Lax715214Proofs.Band.Poly
