import Lax715214Proofs.Live

namespace Lax715214Proofs
open Finset Classical
noncomputable section

/-- Finite reachability, including a validity test at each position. -/
def accessible {α : Type} (U : Finset α) (good start : α → Prop) (next : α → α → Prop) :=
  closure U (fun s t => good t ∧ (start t ∨ ∃ u ∈ s, next u t))

variable {α : Type} {U : Finset α} {valid init : α → Prop} {step : α → α → Prop}

theorem accessible_induction {t : α} {p : α → Prop} (ht : t ∈ accessible U valid init step)
    (base : ∀ t, valid t → init t → p t)
    (trans : ∀ u t, valid u → valid t → step u t → p u → p t) : p t := by
  suffices valid t ∧ p t from this.2
  apply closure_induction (p := fun u => valid u ∧ p u) ht
  rintro s _ ih t _ ⟨v,a|⟨u,h,b⟩⟩
  · exact ⟨v,base t v a⟩
  exact ⟨v,trans u t (ih u h).1 v b (ih u h).2⟩

theorem accessible_run {n : ℕ} (a : ℕ → α) (h : ∀ j ≤ n, a j ∈ U)
    (v : ∀ j, valid (a j)) (b : init (a 0)) (r : ∀ j, step (a j) (a (j+1))) :
    a n ∈ accessible U valid init step := by
  induction n with
  | zero => exact closure_closed (h _ le_rfl) ⟨v _,.inl b⟩
  | succ n ih =>
    exact closure_closed (h _ le_rfl) ⟨v _,.inr ⟨_,ih fun i l => h _ (Nat.le_succ_of_le l),r n⟩⟩

abbrev Pairing := Trace × Trace
abbrev Triple := Trace × Trace × Trace

def initialHide (t : Pairing) := t.1.2 = [] ∧ t.2.2 = []

def nextHide (t u : Pairing) :=
  ∃ a ∈ range 2, ∃ b ∈ range 2,
    ReadStep t.1 u.1 a ∧ WriteStep t.2 u.2 b ∧ a ≤ b

def hiddenPairs (E : Edges) (B : Vertices) (F : Finset Trace) :=
  accessible (F ×ˢ F) (fun t => Hide E B t.1.1 t.2.1) initialHide nextHide

def initialAdd (P₀ : Family) (X Y A B : Vertices) (t : Triple) :=
  t.1.2 = [] ∧ t.2.1.2 = [] ∧ t.2.2.2 = [] ∧
  Marked P₀ X A ∧ Marked P₀ Y B ∧ t.2.2.1.keys = restrict P₀ (A ∪ B)

def nextAdd (A B : Vertices) (t u : Triple) :=
  ∃ a ∈ range 2, ∃ b ∈ range 2, ∃ c ∈ range 2,
    ReadStep t.1 u.1 a ∧ ReadStep t.2.1 u.2.1 b ∧ WriteStep t.2.2 u.2.2 c ∧
    Compatible A B t.2.2.1.keys u.2.2.1.keys a b c

def triples (E : Edges) (V X Y A B : Vertices) (P₀ : Family) (F : Finset Trace) :=
  accessible (F ×ˢ F ×ˢ F) (fun t => AddFrame E V X Y A B t.1.1 t.2.1.1 t.2.2.1)
    (initialAdd P₀ X Y A B) (nextAdd A B)

end
end Lax715214Proofs
