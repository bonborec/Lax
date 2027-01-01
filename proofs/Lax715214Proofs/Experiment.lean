import Lax715214Proofs.Wiring
import Lax715214Proofs.Rows

/-! Initial roles in a local experiment. The empty set is an extra
stationary role. Its red edges to the pins charge one unit each in
experiments with allowance one. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def roles (M R : Family) := insert (∅ : Vertices) (M ∪ R)

def scheme (E : Edges) (R : Family) (k : ℕ) (X Y : Vertices) : Vertices :=
  if X = ∅ ∨ Y = ∅ then
    if k = 1 ∧ (X ∈ R ∨ Y ∈ R) then {0,1} else {0}
  else if X ∈ R ∧ Y ∈ R then {0} else color E X Y

structure Experiment (E : Edges) (S D : Vertices) (M R : Family) (k : ℕ) : Prop where
  parts : Parts (flat M) M
  outside : Disjoint D (flat M)
  dis : Disjoint M R
  buffers : ∀ X ∈ M, ¬ Link E D X
  pins : ∀ X ∈ R, X.Nonempty ∧ X ⊆ S ∧ ¬ X ⊆ D ∪ flat M ∧ ∀ d ∈ D, ¬ Red E X {d}
  maxM : M.card ≤ 2
  maxR : R.card ≤ 2
  cost : k = 1 ∨ k = 2
  legal : Legal E R k M

variable {E : Edges} {V J X Y Z U A B D T S : Vertices} {P Q L K R M : Family}
    {a b : Vertices → ℕ} {x y k : ℕ} {q : Paint}

theorem role_left (R : Family) (x : X ∈ M) : X ∈ roles M R :=
  mem_insert_of_mem (mem_union_left _ x)
theorem role_right (M : Family) (x : X ∈ R) : X ∈ roles M R :=
  mem_insert_of_mem (mem_union_right _ x)
theorem role_zero (M R : Family) : ∅ ∈ roles M R := mem_insert_self _ _

theorem scheme_symm (E : Edges) (R : Family) (k : ℕ) (X Y : Vertices) :
    scheme E R k X Y = scheme E R k Y X := by
  unfold scheme
  simp only [color_comm E X Y,or_comm,and_comm]

namespace Experiment

variable (h : Experiment E S D M R k)
include h

theorem small : (roles M R).card ≤ 5 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add h.maxM h.maxR)) 1)

theorem nonempty (m : X ∈ M ∪ R) : X.Nonempty :=
  (mem_union.mp m).elim (fun a => h.parts.ne a) (fun a => (h.pins _ a).1)

theorem initial : Parts (D ∪ flat M) (singles D ∪ M) :=
  (singles_parts _).union h.parts h.outside

theorem data (x : X ∈ M) (y : Y ∈ M ∪ R) :
    scheme E R k X Y = color E X Y := by
  simp [scheme,(h.parts.ne x).ne_empty,(h.nonempty y).ne_empty,disjoint_left.mp h.dis x]

theorem ghost (x : X ∈ M) : scheme E R k X ∅ = {0} := by
  have n : (∅ : Vertices) ∉ R := fun e => (h.pins _ e).1.ne_empty rfl
  simp [scheme,n,disjoint_left.mp h.dis x]

theorem pattern : Pattern (roles M R) (scheme E R k) := by
  constructor
  · exact fun _ _ _ _ => scheme_symm _ _ _ _ _
  · intro X Y _ _ _
    unfold scheme
    split
    · split <;> simp
    split
    · simp
    exact color_sub _ _ _
  · intro X Y x y _
    unfold scheme
    split
    · split <;> simp
    next n =>
      split
      · simp
      obtain ⟨_,u⟩ := h.nonempty ((mem_insert.mp x).resolve_left (fun e => n (.inl e)))
      obtain ⟨_,v⟩ := h.nonempty ((mem_insert.mp y).resolve_left (fun e => n (.inr e)))
      exact ⟨_,ink_mem _ u v⟩
  intro X x
  rcases mem_insert.mp x with rfl|a
  · apply le_trans _ h.maxR
    apply card_le_card
    intro Y y
    obtain ⟨_,_,u⟩ := mem_filter.mp y
    have n : (∅ : Vertices) ∉ R := fun e => (h.pins _ e).1.ne_empty rfl
    by_contra v
    simp [scheme,n,v,Both] at u
  rcases mem_union.mp a with m|r
  · apply le_trans _ (h.legal.mobile m)
    apply card_le_card
    intro Y y
    obtain ⟨v,n,u⟩ := mem_filter.mp y
    rcases mem_insert.mp v with rfl|v
    · simp [h.ghost m,Both] at u
    rw [h.data m v] at u
    exact mem_redSet.mpr ⟨v,n,u⟩
  let G := redSet E M X
  let A := if k = 1 then insert (∅ : Vertices) G else G
  have bound : A.card ≤ 2 := by
    have t : G.card ≤ k := h.legal.pins r
    have := h.cost
    unfold A
    split
    · exact (card_insert_le _ _).trans (by omega)
    omega
  apply le_trans _ bound
  apply card_le_card
  intro Y y
  obtain ⟨v,n,u⟩ := mem_filter.mp y
  have e := (h.pins _ r).1.ne_empty
  rcases mem_insert.mp v with rfl|v
  · by_cases z : k = 1
    · simp [A,z]
    simp [scheme,z,Both] at u
  have t := (h.nonempty v).ne_empty
  rcases mem_union.mp v with m|s
  · rw [scheme_symm,h.data m (mem_union_right M r)] at u
    have z : Y ∈ G := mem_redSet.mpr ⟨m,n,Red.symm u⟩
    unfold A
    split
    · exact mem_insert_of_mem z
    exact z
  simp [scheme,e,t,r,s,Both] at u

end Experiment
end
end Lax715214Proofs
