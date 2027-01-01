import Lax808846.Ram

namespace Lax715214Proofs.Machine

/-- Atoms and binary cells. Atoms need not be distinct from pointers at the
machine level. The operations used at a given position determine its type. -/
inductive Tree where
  | num : ℕ → Tree
  | pair : Tree → Tree → Tree

def Tree.weight : Tree → ℕ
  | .num a => a + 1
  | .pair a b => a.weight + b.weight + 1

inductive Op
  | add | sub | mul

def Op.fn : Op → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- Expressions evaluated with one input value, returning one value.
`read` looks up a word in the immutable input array. -/
inductive Term
  | skip
  | lit (n : ℕ)
  | read
  | op (o : Op)
  | left
  | right
  | seq (s t : Term)
  | both (s t : Term)
  | branch (yes no : Term)
  | loop (body : Term)

open Tree Term

/-- Costs charge for each instruction and also dominate the magnitudes
of newly computed numbers. A loop continues until the first component
of its state is zero, then returns the second component. -/
inductive Eval (x : List ℕ) : Term → Tree → Tree → ℕ → Prop
  | skip {a} : Eval x .skip a a 0
  | lit {a n} : Eval x (.lit n) a (.num n) (n+1)
  | read {i v} (h : x[i]?.getD 0 = v) : Eval x .read (.num i) (.num v) (v+1)
  | op {o : Op} {i j} :
      Eval x (.op o) (.pair (.num i) (.num j)) (.num (o.fn i j)) (o.fn i j+4)
  | left {a b} : Eval x .left (.pair a b) a 1
  | right {a b} : Eval x .right (.pair a b) b 2
  | seq {s t a b c i j} (u : Eval x s a b i) (v : Eval x t b c j) :
      Eval x (.seq s t) a c (i+j)
  | both {s t a b c i j} (u : Eval x s a b i) (v : Eval x t a c j) :
      Eval x (.both s t) a (.pair b c) (i+j+7)
  | pos {s t d a b i} (h : d ≠ .num 0) (u : Eval x s a b i) :
      Eval x (.branch s t) (.pair d a) b (i+5)
  | neg {s t a b i} (u : Eval x t a b i) :
      Eval x (.branch s t) (.pair (.num 0) a) b (i+5)
  | stop {s a} : Eval x (.loop s) (.pair (.num 0) a) a 4
  | next {s d a b c i j} (h : d ≠ .num 0)
      (u : Eval x s (.pair d a) b i) (v : Eval x (.loop s) b c j) :
      Eval x (.loop s) (.pair d a) c (i+j+3)

end Lax715214Proofs.Machine
