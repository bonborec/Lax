import Lax715214Proofs.Waiting

/-! A local contraction with stationary parts. Only the mobile
partition changes. Stationary parts have a common allowance of one or
two for red neighbors among the mobile parts. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

structure Legal (E : Edges) (R : Family) (k : ℕ) (P : Family) : Prop where
  mobile : ∀ ⦃X⦄, X ∈ P → (redSet E (P ∪ R) X).card ≤ 2
  pins : ∀ ⦃X⦄, X ∈ R → (redSet E P X).card ≤ k

inductive Walk (check : Family → Prop) (P : Family) : Family → Prop
  | start : check P → Walk check P P
  | snoc {Q R} : Walk check P Q → Move Q R → check R → Walk check P R

abbrev Play (E : Edges) (R : Family) (k : ℕ) := Walk (Legal E R k)

variable {E F : Edges} {V W X Y Z U A B M D T S : Vertices} {P Q L K R : Family}
    {k i j : ℕ} {check good : Family → Prop}

namespace Walk

theorem trans (a : Walk check P Q) (b : Walk check Q R) : Walk check P R := by
  induction b with
  | start => exact a
  | snoc _ m h ih => exact ih.snoc m h

theorem parts (a : Walk check P Q) (p : Parts V P) : Parts V Q := by
  induction a with
  | start => exact p
  | snoc _ m _ ih => exact ih.move m

theorem refines (a : Walk check P Q) : Refines P Q := by
  induction a with
  | start => exact .refl _
  | snoc _ m _ ih => exact ih.trans m.refines

theorem map (a : Walk check P Q) (p : Parts V P) (f : Family → Family)
    (step : ∀ {U T}, Parts V U → Refines P U → Move U T → Refines T Q → Move (f U) (f T))
    (ok : ∀ {U}, Parts V U → Refines P U → Refines U Q → check U → good (f U)) :
    Walk good (f P) (f Q) := by
  suffices ∀ {R}, Walk check P R → Refines R Q → Walk good (f P) (f R) from this a (.refl _)
  intro R r
  induction r with
  | start h => exact fun u => .start (ok p (.refl _) u h)
  | snoc b m h ih =>
    intro u
    exact (ih (m.refines.trans u)).snoc (step (b.parts p) b.refines m u)
      (ok ((b.parts p).move m) (b.refines.trans m.refines) u h)

theorem reach (a : Walk (Width E) P Q) : Reach E P Q := by
  induction a with
  | start w => exact .start w
  | snoc _ m w ih => exact ih.move m w

theorem wait (a : Walk check P Q) (p : Parts V P) (r : Parts W R)
    (d : Disjoint V W) (ok : ∀ {U}, Parts V U → Refines U Q → check U → good (U ∪ R)) :
    Walk good (P ∪ R) (Q ∪ R) := by
  refine a.map p (· ∪ R) ?_ (fun u _ v h => ok u v h)
  intro U T u _ m _
  rcases m with rfl|b
  · exact .inl rfl
  exact .inr (b.union (u.apart r d))

end Walk

theorem Reach.walk (a : Reach E P Q) : Walk (Width E) P Q := by
  induction a with
  | start h => exact .start h
  | snoc _ m w ih => exact ih.snoc (.inr m) w

theorem History.walk (H : History E V) (le : i ≤ j)
    (v : ∀ t, i ≤ t → t ≤ j → check (restrict (H.part t) X)) :
    Walk check (restrict (H.part i) X) (restrict (H.part j) X) := by
  induction j,le using Nat.le_induction with
  | base => exact .start (v _ le_rfl le_rfl)
  | succ j m ih =>
    exact (ih (fun t a b => v t a (Nat.le_succ_of_le b))).snoc
      ((H.move j).restrict (H.parts j) _) (v _ (Nat.le_succ_of_le m) le_rfl)

end
end Lax715214Proofs
