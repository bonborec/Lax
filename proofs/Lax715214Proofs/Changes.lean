import Lax715214Proofs.Alphabet

/-! Counting changes without naming the instants at which they occur. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def faults (n : ℕ) (u : ℕ → Prop) := (range n).filter (fun i => ¬u i)

def Almost (c : ℕ) (u : ℕ → Prop) := ∀ n, (faults n u).card ≤ c

def Changes {α : Type} (c : ℕ) (u : ℕ → α) := Almost c fun i => u i = u (i+1)

variable {α β : Type} {a b c n i j : ℕ} {u v : ℕ → Prop}

theorem mem_faults : i ∈ faults n u ↔ i ∈ range n ∧ ¬u i := mem_filter

theorem Almost.weaken (h : Almost a u) (ab : a ≤ b) : Almost b u :=
  fun n => (h n).trans ab

theorem Almost.imp (h : Almost a u) (g : ∀ i, u i → v i) : Almost a v := by
  intro n
  apply le_trans _ (h n)
  apply card_le_card
  intro i hi
  obtain ⟨m,e⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨m,e ∘ g i⟩

theorem Almost.and (h : Almost a u) (k : Almost b v) : Almost (a+b) (fun i => u i ∧ v i) := by
  intro n
  apply le_trans _ ((card_union_le _ _).trans (Nat.add_le_add (h n) (k n)))
  apply card_le_card
  intro i hi
  simp only [faults,mem_union,mem_filter] at *
  tauto

theorem Almost.all {s : Finset α} {p : α → ℕ → Prop}
    (h : ∀ x ∈ s, Almost a (p x)) : Almost (s.card * a) (fun i => ∀ x ∈ s, p x i) := by
  intro n
  apply le_trans _ (card_biUnion_le_card_mul s (fun x => faults n (p x)) _ (fun x hx => h x hx n))
  apply card_le_card
  intro i hi
  obtain ⟨m,r⟩ := mem_faults.mp hi
  push Not at r
  obtain ⟨x,hx,t⟩ := r
  exact mem_biUnion.mpr ⟨_,hx,mem_filter.mpr ⟨m,t⟩⟩

theorem Almost.all_le {s : Finset α} {p : ℕ → α → Prop} (l : s.card ≤ b)
    (h : ∀ x ∈ s, Almost a (fun i => p i x)) :
    Almost (b * a) (fun i => ∀ x ∈ s, p i x) :=
  (Almost.all (p := fun x i => p i x) h).weaken (Nat.mul_le_mul_right _ l)

theorem changes_of_finite {t : Finset α} {f : ℕ → α} (l : t.card ≤ c)
    (bound : ∀ i, f i ∈ t) (nr : ∀ i j, i < j → f i = f j → f i = f (i+1)) :
    Changes c f := by
  intro n
  apply le_trans _ l
  apply card_le_card_of_injOn f (fun i _ => bound i)
  intro i hi j hj e
  rcases lt_trichotomy i j with ij|ij|ji
  · exact False.elim ((mem_filter.mp hi).2 (nr i j ij e))
  · exact ij
  exact False.elim ((mem_filter.mp hj).2 (nr j i ji e.symm))

theorem changes_mono {t : Finset (Finset α)} {f : ℕ → Finset α}
    (l : t.card ≤ c) (bound : ∀ i, f i ∈ t) (mono : ∀ {i j}, i ≤ j → f i ⊆ f j) :
    Changes c f :=
  changes_of_finite l bound fun i j ij e => Subset.antisymm (mono (Nat.le_succ _))
    (by rw [e];exact mono ij)

theorem changes_anti {t : Finset (Finset α)} {f : ℕ → Finset α}
    (l : t.card ≤ c) (bound : ∀ i, f i ∈ t) (anti : ∀ {i j}, i ≤ j → f j ⊆ f i) :
    Changes c f :=
  changes_of_finite l bound fun i j ij e => Subset.antisymm
    (by rw [e];exact anti ij) (anti (Nat.le_succ _))

theorem almost_mono {p : ℕ → Prop} (m : ∀ {i j}, i ≤ j → p i → p j) :
    Almost 2 (fun i => p i ↔ p (i+1)) := by
  have eq {i j} : bit (p i) = bit (p j) ↔ (p i ↔ p j) :=
    ⟨fun h => by rw [← bit_one (p := p i),h,bit_one],fun h => by rw [h]⟩
  have h : Changes 2 (fun i => bit (p i)) := by
    refine changes_of_finite (card_range 2).le (fun i => mem_range.mpr (Nat.lt_succ_of_le (bit_le _))) ?_
    intro i j ij e
    exact eq.mpr ⟨m (Nat.le_succ _),fun u => (eq.mp e).mpr (m ij u)⟩
  exact Almost.imp h fun _ => eq.mp

theorem Changes.weaken {f : ℕ → α} (h : Changes a f) (le : a ≤ b) : Changes b f :=
  Almost.weaken h le

theorem Refines.piece {P Q : Family} (h : Refines P Q) (K : Vertices) : piece P K ⊆ piece Q K := by
  intro x hx
  obtain ⟨T,t,xt⟩ := mem_flat.mp hx
  obtain ⟨u,n⟩ := mem_near.mp t
  obtain ⟨D,d,l⟩ := h u
  exact mem_flat.mpr ⟨D,mem_near.mpr ⟨d,n.mono (inter_subset_inter l Subset.rfl)⟩,l xt⟩

end
end Lax715214Proofs
