import Lax715214Proofs.Bulk

/-! Scheduling whole-branch arrivals by earliest completion. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def Partial (D X : Vertices) := (D ∩ X).Nonempty ∧ ¬ D ⊆ X

def AtOnce (P : ℕ → Vertices) (F : Family) (i j : ℕ) :=
  ∃ D ∈ F, ∃ t, i ≤ t ∧ t < j ∧ Disjoint D (P t) ∧ D ⊆ P (t+1)

structure Visit (P : ℕ → Vertices) (F : Family) (i j : ℕ) (D : Vertices) : Prop where
  mem : D ∈ F
  apart : Disjoint D (P i)
  done : D ⊆ P j
  time : ∃ t, i < t ∧ t < j ∧ Partial D (P t)

inductive Visits (P : ℕ → Vertices) (F : Family) (j : ℕ) : ℕ → ℕ → Prop
  | nil {i} : i ≤ j → Visits P F j i 0
  | cons {i k D n} : Visit P F i k D → Visits P F j k n → Visits P F j i (n+1)

variable {P : ℕ → Vertices} {F G L : Family} {D : Vertices} {i j k t n : ℕ}

theorem Visit.lt (v : Visit P F i j D) : i < j := by
  obtain ⟨_,u,w,_⟩ := v.time
  exact u.trans w

theorem Visits.le (v : Visits P F j i n) : i ≤ j := by
  induction v with
  | nil a => exact a
  | cons h _ ih => exact h.lt.le.trans ih

theorem Visits.split (v : Visits P F j i (n+1)) :
    ∃ k D, Visit P F i k D ∧ Visits P F j k n := by
  cases v with
  | cons a b => exact ⟨_,_,a,b⟩

theorem Visits.schedule
    (sparse : ∀ t, i ≤ t → t ≤ j → (partials F (P t)).card < 1000)
    (slow : ¬ AtOnce P F i j) (sub : G ⊆ F) (le : i ≤ j)
    (apart : ∀ D ∈ G, Disjoint D (P i)) (done : ∀ D ∈ G, D ⊆ P j)
    (large : 2000*n ≤ G.card) (ne : ∀ D ∈ F, D.Nonempty) :
    Visits P F j i n := by
  induction n generalizing i G with
  | zero => exact .nil le
  | succ n ih =>
    obtain ⟨D,d⟩ := card_pos.mp (show 0 < G.card by omega)
    have first : ∃ t, i ≤ t ∧ ∃ X ∈ G, X ⊆ P t := ⟨j,le,_,d,done D d⟩
    let r := Nat.find first
    have rj : r ≤ j := Nat.find_min' first ⟨le,D,d,done D d⟩
    obtain ⟨ir,X,x,endX⟩ := Nat.find_spec first
    change i ≤ r at ir
    change X ⊆ P r at endX
    have lt : i < r := by
      obtain ⟨u,h⟩ := ne _ (sub x)
      exact lt_of_le_of_ne ir (fun e => disjoint_left.mp (apart _ x) h (e.symm ▸ endX h))
    let t := r - 1
    have it : i ≤ t := by unfold t;omega
    have tr : t+1 = r := by unfold t;omega
    have touch (Y) (y : Y ∈ G) (f : Y ⊆ P r) : Y ∈ partials F (P t) := by
      refine mem_partials.mpr ⟨sub y,not_disjoint_iff_nonempty_inter.mp ?_,?_⟩
      · exact fun a => slow ⟨_,sub y,t,it,by omega,a,tr.symm ▸ f⟩
      intro a
      have b : r ≤ t := Nat.find_min' first ⟨it,Y,y,a⟩
      omega
    have q := (mem_partials.mp (touch X x endX)).2
    have v : Visit P F i r X := by
      refine ⟨sub x,apart _ x,endX,t,lt_of_le_of_ne it ?_,by omega,q⟩
      intro eq
      obtain ⟨u,h⟩ := q.1
      exact disjoint_left.mp (apart _ x) (mem_inter.mp h).1 (eq.symm ▸ (mem_inter.mp h).2)
    let B := partials F (P t) ∪ partials F (P r)
    have b : B.card ≤ 2000 := (card_union_le _ _).trans (by
      have := sparse t it (by omega)
      have := sparse r ir rj
      omega)
    refine .cons v (ih (G := G \ B) (fun u a => sparse u (ir.trans a)) ?_
      (sdiff_subset.trans sub) rj ?_ (fun _ m => done _ (mem_sdiff.mp m).1) ?_)
    · rintro ⟨Y,y,u,a,g⟩
      exact slow ⟨_,y,_,ir.trans a,g⟩
    · intro Y y
      obtain ⟨z,m⟩ := mem_sdiff.mp y
      apply disjoint_left.mpr
      intro u h k
      by_cases endY : Y ⊆ P r
      · exact m (mem_union_left _ (touch Y z endY))
      exact m (mem_union_right _ (mem_partials.mpr ⟨sub z,⟨u,mem_inter.mpr ⟨h,k⟩⟩,endY⟩))
    have := le_card_sdiff B G
    omega

end
end Lax715214Proofs
