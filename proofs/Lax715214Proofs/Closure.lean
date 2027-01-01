import Lax715214Proofs.Feasible

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {α β I : Type} {U : Finset α} {r : Finset α → α → Prop}

/-- Add all elements justified by the current set in one round. -/
def grow (U : Finset α) (r : Finset α → α → Prop) (s : Finset α) :=
  U.filter (fun a => a ∈ s ∨ r s a)

def stages (U : Finset α) (r : Finset α → α → Prop) : ℕ → Finset α
  | 0 => ∅
  | n+1 => grow U r (stages U r n)

def closure (U : Finset α) (r : Finset α → α → Prop) := stages U r U.card

theorem stages_sub (U : Finset α) (r) (i : ℕ) : stages U r i ⊆ U := by
  cases i
  · exact empty_subset _
  · exact filter_subset _ _

theorem closure_sub (U : Finset α) (r) : closure U r ⊆ U := stages_sub U _ _

theorem stages_mono (U : Finset α) (r) (i : ℕ) :
    stages U r i ⊆ stages U r (i+1) :=
  fun _ ha => mem_filter.mpr ⟨stages_sub _ _ _ ha,.inl ha⟩

theorem closure_closed {a : α} (ha : a ∈ U) (just : r (closure U r) a) :
    a ∈ closure U r := by
  have aux (i : ℕ) :
      stages U r i = stages U r (i+1) ∨ i < (stages U r (i+1)).card := by
    induction i with
    | zero =>
      by_cases h : stages U r 1 = ∅
      · exact .inl h.symm
      · exact .inr (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
    | succ i ih =>
      rcases ih with eq | le
      · exact .inl (congrArg (grow U r) eq)
      by_cases e : stages U r (i+1) = stages U r (i+1+1)
      · exact .inl e
      · exact .inr (lt_of_le_of_lt le (card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨stages_mono _ _ _,e⟩)))
  have eq := (aux U.card).resolve_right (Nat.not_lt_of_le (card_le_card (stages_sub U r _)))
  unfold closure
  rw [eq]
  exact mem_filter.mpr ⟨ha,.inr just⟩

theorem closure_induction {p : α → Prop} {a : α} (ha : a ∈ closure U r)
    (step : ∀ s ⊆ U, (∀ b ∈ s, p b) → ∀ b ∈ U, r s b → p b) : p a := by
  suffices ∀ i, ∀ b ∈ stages U r i, p b from this _ a ha
  intro i
  induction i with
  | zero => simp [stages]
  | succ i ih =>
    intro b hb
    obtain ⟨h,h'⟩ := mem_filter.mp hb
    exact h'.elim (ih b) (step _ (stages_sub _ _ _) ih b h)

variable [Pack α] [Ranked α] [Pack β] [Ranked β]
    {C : Context I} {s : I → Finset α} {f : I → Finset α → α → Prop}

theorem Can.closure (h : Can C s)
    (step : ∀ {J : Type} {D : Context J} (π : J → I) (u : J → Finset α) (a : J → α),
      (∀ {β : Type} [Pack β] {x : I → β}, Can C x → Can D (fun j => x (π j))) →
      (∀ {x : I → ℕ}, Small C x → Small D (fun j => x (π j))) →
      Can D u → Can D a → Can D (fun j => f (π j) (u j) (a j))) :
    Can C (fun i => Lax715214Proofs.closure (s i) (f i)) := by
  refine h.card.subsets (f := fun i j => stages (s i) (f i) j) h (.empty _)
    (fun _ _ _ => stages_sub _ _ _) ?_
  intro _ ih
  have hs := h.inRound (fun i => (s i).card) (fun i j => stages (s i) (f i) j)
  apply Can.filter (p := fun j a => a ∈ stages (s j.1) (f j.1) j.2.val ∨
    f j.1 (stages (s j.1) (f j.1) j.2.val) a) hs
  apply (hs.member.mem (ih.lift _)).or
  refine step (J := Member (fun a : Round (fun i => (s i).card) => s a.1))
    (fun j => j.1.1) (fun j => stages (s j.1.1) (f j.1.1) j.1.2.val)
    (fun j => j.2.val) ?_ ?_ (ih.lift _) hs.member
  · intro β _ x k; exact (k.inRound _ _).lift _
  · intro x k; exact (k.extend _ _).extend _ _

end
end Lax715214Proofs
