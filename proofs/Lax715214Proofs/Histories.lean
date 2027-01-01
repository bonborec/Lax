import Lax715214Proofs.Colors

namespace Lax715214Proofs
open Finset

/-- A sequence of contractions, all of width at most two. The initial
family need not be discrete and the terminal family need not be trivial. -/
inductive Reach (E : Edges) (P : Family) : Family → Prop
  | start : Width E P → Reach E P P
  | snoc {Q R} : Reach E P Q → Join Q R → Width E R → Reach E P R

def Accept (E : Edges) (V : Vertices) : Prop :=
  ∃ Q, Reach E (singles V) Q ∧ Q.card ≤ 1

variable {V X Y A B : Vertices} {P Q R T : Family} {E : Edges} {i j : ℕ}

theorem Reach.first (h : Reach E P Q) : Width E P := by
  induction h with
  | start h => exact h
  | snoc _ _ _ ih => exact ih

theorem Reach.last (h : Reach E P Q) : Width E Q := by
  cases h with
  | start h => exact h
  | snoc _ _ h => exact h

theorem Reach.trans (h : Reach E P Q) (k : Reach E Q R) : Reach E P R := by
  induction k with
  | start => exact h
  | snoc _ j w ih => exact ih.snoc j w

theorem Reach.parts (h : Reach E P Q) (p : Parts V P) : Parts V Q := by
  induction h with
  | start => exact p
  | snoc _ j _ ih => exact ih.join j

theorem Reach.refines (h : Reach E P Q) : Refines P Q := by
  induction h with
  | start => exact .refl _
  | snoc _ j _ ih => exact ih.trans j.refines

theorem Reach.move (h : Reach E P Q) (j : Move Q R) (w : Width E R) : Reach E P R := by
  rcases j with rfl|j
  · exact h
  exact h.snoc j w

theorem Reach.project (h : Reach E P Q) (p : Parts V P) (X : Vertices) :
    Reach E (restrict P X) (restrict Q X) := by
  induction h with
  | start w => exact .start (w.restrict X)
  | snoc h j w ih => exact ih.move (j.restrict (h.parts p) X) (w.restrict X)

theorem Accept.project (h : Accept E V) (x : X ⊆ V) : Accept E X := by
  obtain ⟨Q,h,q⟩ := h
  have k := h.project (singles_parts V) X
  rw [restrict_singles x] at k
  exact ⟨_,k,(restrict_card_le _ _).trans q⟩

theorem finish_small (p : Parts V P) (w : Width E P) (k : P.card ≤ 4) :
    ∃ Q, Reach E P Q ∧ Q.card ≤ 1 := by
  generalize he : P.card = n at *
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases small : P.card ≤ 1
    · exact ⟨_,.start w,small⟩
    obtain ⟨A,a,B,b,ne⟩ := one_lt_card.mp (Nat.lt_of_not_ge small)
    have j : Join P (merge P A B) := ⟨A,a,B,b,ne,rfl⟩
    have le := j.card p
    have w' := width_small E (show (merge P A B).card ≤ 3 by omega)
    obtain ⟨Q,h,q⟩ := ih _ (by omega : (merge P A B).card < n) (p.join j) w' rfl (by omega)
    exact ⟨_,((Reach.start w).snoc j w').trans h,q⟩

/-- A strict 2-sequence from the discrete partition. The last partition
is repeated indefinitely, so that taking a later ancestor is total. -/
structure History (E : Edges) (V : Vertices) where
  len : ℕ
  part : ℕ → Family
  init : part 0 = singles V
  parts : ∀ i, Parts V (part i)
  width : ∀ i, Width E (part i)
  step : ∀ i, i < len → Join (part i) (part (i+1))
  rest : ∀ i, len ≤ i → part i = part len

namespace History

variable (H : History E V)

def Full := (H.part H.len).card ≤ 1

theorem move (i : ℕ) : Move (H.part i) (H.part (i+1)) := by
  by_cases e : i < H.len
  · exact .inr (H.step i e)
  exact .inl ((H.rest _ (by omega)).trans (H.rest _ (by omega)).symm)

theorem segment (le : i ≤ j) : Reach E (H.part i) (H.part j) := by
  induction j, le using Nat.le_induction with
  | base => exact .start (H.width i)
  | succ j _ ih => exact ih.move (H.move j) (H.width _)

theorem refines (le : i ≤ j) : Refines (H.part i) (H.part j) :=
  (H.segment le).refines

theorem fromStart (i : ℕ) : Reach E (singles V) (H.part i) := by
  rw [← H.init]
  exact H.segment (Nat.zero_le _)

def nil (E : Edges) (V : Vertices) : History E V where
  len := 0
  part _ := singles V
  init := rfl
  parts _ := singles_parts _
  width _ := width_singles _ _
  step _ h := by omega
  rest _ _ := rfl

def push (h : Join (H.part H.len) P) (w : Width E P) : History E V where
  len := H.len+1
  part i := if i ≤ H.len then H.part i else P
  init := by simp [H.init]
  parts i := by split; exact H.parts _; exact (H.parts _).join h
  width i := by split; exact H.width _; exact w
  step i hi := by
    rw [if_pos (show i ≤ H.len by omega)]
    split
    · exact H.step i (by omega)
    · rw [show i = H.len by omega];exact h
  rest i hi := by simp [show ¬i ≤ H.len by omega]

/-- Every legal continuation can be appended without changing any
previous partition. -/
theorem append (h : Reach E (H.part H.len) P) :
    ∃ K : History E V, H.len ≤ K.len ∧ K.part K.len = P ∧ ∀ i ≤ H.len, K.part i = H.part i := by
  induction h with
  | start => exact ⟨H,le_rfl,rfl,fun _ _ => rfl⟩
  | snoc h j w ih =>
    obtain ⟨K,le,e,eq⟩ := ih
    rw [← e] at j
    exact ⟨K.push j w,Nat.le_succ_of_le le,by simp [push],fun i hi =>
      by simpa [push,hi.trans le] using eq i hi⟩

end History

theorem Accept.history (h : Accept E V) : ∃ H : History E V, H.Full := by
  obtain ⟨Q,h,q⟩ := h
  obtain ⟨H,_,e,_⟩ := (History.nil E V).append h
  exact ⟨H,by unfold History.Full;rw [e];exact q⟩

theorem Reach.complete (init : Reach E (singles V) P) (h : Reach E P Q) (endSize : Q.card ≤ 4) :
    ∃ (H : History E V) (i j : ℕ), H.Full ∧ i ≤ j ∧ j ≤ H.len ∧ H.part i = P ∧ H.part j = Q := by
  obtain ⟨R,k,l⟩ := finish_small ((init.trans h).parts (singles_parts _)) h.last endSize
  obtain ⟨H,_,e,_⟩ := (History.nil E V).append init
  obtain ⟨J,le,f,u⟩ := H.append (e.symm ▸ h)
  obtain ⟨K,le',g,v⟩ := J.append (P := R) (f.symm ▸ k)
  exact ⟨K,H.len,J.len,by unfold History.Full;rw [g];exact l,le,le',
    (v _ le).trans ((u _ le_rfl).trans e),(v _ le_rfl).trans f⟩

end Lax715214Proofs
