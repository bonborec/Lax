import Mathlib.Data.Nat.Basic

/-!
---
title: Unary 3-partition (decision problem definition).
type: definition
---
The $3m$ indexed items have total weight $mb$. Each bin must contain
three indices of total weight $b$. Items and bins are numbered from zero.
-/
namespace Lax334601.ThreePartition

structure Instance where
  m : Nat
  b : Nat
  a : Nat → Nat
  positive : 0 < m
  bounds : ∀ i, i < 3*m → b < 4*a i ∧ 2*a i < b
  -- List.range lists the indices from 0 to 3m − 1. Replace each by its weight (map), then require their sum to be mb.
  total : ((List.range (3*m)).map a).sum = m*b

-- Define YES-instances.
def Solves (A : Instance) : Prop :=
  ∃ f : Nat → Nat, (∀ j, j < 3*A.m → f j < A.m) ∧
    ∀ q, q < A.m →
      -- Call the list of indices assigned to q “bin”. The filter keeps j exactly when the test f j == q succeeds.
      let bin := (List.range (3*A.m)).filter fun j => f j == q
      bin.length = 3 ∧ (bin.map A.a).sum = A.b

end Lax334601.ThreePartition
