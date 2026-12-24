import Lax334601Proofs.CW7.Leaf
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
Arbitrary full binary trees, families of jobs with named connected
components, and the placement relation on multisets of requested sizes.
-/

namespace Lax334601Proofs.CW7
set_option autoImplicit false

inductive Shape where
  | leaf
  | fork (l r : Shape)

namespace Shape

def pair {α : Type*} (x y : α) (b : Bool) : α := if b then y else x

def board : Shape → Board
  | .leaf => Leaf.board
  | .fork l r => Branch.board (pair l.board r.board)

def cap : Shape → ℕ
  | .leaf => 1
  | .fork l r => l.cap + r.cap

theorem positive (t : Shape) : 0 < t.cap := by
  induction t <;> simp only [cap] <;> omega

end Shape

/-- The properties used of a disjoint union of connected jobs. -/
structure Tasks (I : Type) where
  J : Jobs
  owner : J.V → I
  base : I → J.V
  named : ∀ i, owner (base i) = i
  center : ∀ i, J.col (base i) = none
  colors : ∀ i b, ∃ v, owner v = i ∧ J.col v = some b
  inner : ∀ v w, J.edge v w → owner v = owner w
  apart : ∀ v w, J.col v = none → J.col w = none → ¬ J.edge v w
  connected : ∀ i (s : J.V → Bool),
    (∀ v w, owner v = i → owner w = i → J.edge v w → s v = s w) →
    ∀ v, owner v = i → s v = s (base i)

namespace Tasks
variable {I : Type} (F : Tasks I)
def active (U : Finset I) : F.J.V → Prop := fun v => F.owner v ∈ U
def feasible (t : Shape) (U : Finset I) := Feasible t.board F.J (F.active U)

variable {U : Finset I}

theorem several (h : 1 < U.card) : Several F.J (F.active U) := by
  obtain ⟨i,hi,j,hj,d⟩ := Finset.one_lt_card.mp h
  have act (k) (hk : k ∈ U) : F.active U (F.base k) := by
    change F.owner (F.base k) ∈ U
    rwa [F.named]
  refine ⟨⟨F.base i,act _ hi,F.center _⟩,?_,fun v w _ _ => F.apart v w,?_⟩
  · intro v _
    obtain ⟨k,hk,ne⟩ : ∃ k ∈ U, F.owner v ≠ k := by
      by_cases e : F.owner v = i
      · exact ⟨j,hj,e ▸ d⟩
      · exact ⟨i,hi,e⟩
    exact ⟨F.base k,act _ hk,F.center _,fun e => ne ((F.inner _ _ e).trans (F.named _)),
      fun e => ne ((F.inner _ _ e).symm.trans (F.named _))⟩
  · intro s g v hv b
    obtain ⟨u,hu,cu⟩ := F.colors (F.owner v) b
    have mem (x) (hx : F.owner x = F.owner v) : F.active U x := by
      unfold active
      rw [hx]; exact hv
    have c := F.connected (F.owner v) s (fun _ _ x y => g _ _ (mem _ x) (mem _ y))
    exact ⟨u,mem _ hu,(c u hu).trans (c v rfl).symm,cu⟩

theorem leaf (h : F.feasible .leaf U) : U.card ≤ 1 := by
  by_contra! h'
  exact Leaf.impossible (F.several h') h

theorem fork {l r} (h : F.feasible (.fork l r) U) (many : 1 < U.card) :
    ∃ A B : Finset I, U.val = A.val + B.val ∧ F.feasible l A ∧ F.feasible r B := by
  obtain ⟨s,g,k⟩ := Branch.separate (a := Shape.pair l.board r.board) (F.several many) h
  let f (i) := s (F.base i)
  have pick (b) : (fun v => F.active U v ∧ s v = b) = F.active (U.filter fun i => f i = b) := by
    funext v
    unfold active
    simp only [Finset.mem_filter]
    apply propext
    refine and_congr_right (fun hv => ?_)
    have mem (x) (hx : F.owner x = F.owner v) : F.active U x := by
      unfold active
      rwa [hx]
    have e := F.connected (F.owner v) s (fun _ _ x y => g _ _ (mem _ x) (mem _ y)) v rfl
    rw [e]
  have k0 := k false
  have k1 := k true
  rw [pick] at k0 k1
  refine ⟨_,_,?_,k0,k1⟩
  rw [Finset.filter_val,Finset.filter_val]
  simpa only [Bool.not_eq_false] using (Multiset.filter_add_not (fun i => f i = false) U.val).symm

theorem capacity {t : Shape} (h : F.feasible t U) : U.card ≤ t.cap := by
  induction t generalizing U with
  | leaf => exact F.leaf h
  | fork l r il ir =>
    by_cases c : 1 < U.card
    · obtain ⟨A,B,e,x,y⟩ := F.fork h c
      have m := congrArg Multiset.card e
      rw [Multiset.card_add] at m
      exact (le_of_eq m).trans (Nat.add_le_add (il x) (ir y))
    · have := (Shape.fork l r).positive
      omega

end Tasks
end Lax334601Proofs.CW7
