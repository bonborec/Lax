import Lax715214Proofs.Sets
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

namespace Lax715214Proofs
open Machine
open Classical
noncomputable section

variable {α β I : Type} [Pack α] [Ranked α] [Pack β] [Ranked β] {C : Context I}
    {s : I → Finset α} {n : I → ℕ}

theorem Can.powerset (h : Can C s) (k : Small C (fun i => (s i).card)) :
    Can C (fun i => (s i).powerset) := by
  have eq (a : Finset α) : (Lax715214Proofs.elems a).toFinset = a := by ext; simp
  refine (h.elems.suffix (fun _ l => l.toFinset.powerset)
    ((Can.empty _).singleton.congr (by simp)) ?_ ?_).congr (by simp [eq])
  · obtain ⟨p,hp⟩ := h.size
    obtain ⟨q,hq⟩ := ((Small.lit C 2).pow k).bounded
    refine ⟨q*(p*(p+Budget.lit 1)+Budget.lit 1+Budget.lit 1)+Budget.lit 1,fun i l hl => ?_⟩
    have le : l.toFinset ⊆ s i := fun x hx => mem_elems.mp (hl.subset (List.mem_toFinset.mp hx))
    apply (wt_set_bound (b := p.atInput C i * (p.atInput C i + 1)+1) ?_).trans
    · rw [Finset.card_powerset]
      have hle := Nat.pow_le_pow_right (by decide : 2 > 0) (Finset.card_le_card le)
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hle.trans (hq i))) _
    intro a ha
    exact (wt_sub ((Finset.mem_powerset.mp ha).trans le)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul (hp _) (Nat.add_le_add_right (hp _) _)) _)
  · intro a _ ih
    refine (ih.union (ih.image (f := fun j y => Insert.insert (Back.value (l := fun i => Lax715214Proofs.elems (s i)) j) y)
      ((a.lift _).insert ih.member))).congr ?_
    intro j
    rw [List.toFinset_cons,Finset.powerset_insert]

/-- All subsets of size at most a fixed constant. -/
def choices {α : Type} (d : ℕ) (s : Finset α) :=
  s.powerset.filter fun t => t.card ≤ d

@[simp] theorem mem_choices {α : Type} {d : ℕ} {s t : Finset α} :
    t ∈ choices d s ↔ t ⊆ s ∧ t.card ≤ d := by simp [choices]

theorem choices_zero {α : Type} (s : Finset α) : choices 0 s = {∅} := by
  ext t
  simp only [mem_choices,Nat.le_zero,Finset.card_eq_zero,Finset.mem_singleton]
  exact ⟨And.right,fun e => ⟨e.symm ▸ Finset.empty_subset _,e⟩⟩

theorem choices_succ {α : Type} [DecidableEq α] (s : Finset α) (d : ℕ) :
    choices (d+1) s = insert ∅ (s.biUnion fun a => (choices d s).image (insert a)) := by
  ext t
  simp only [mem_choices,Finset.mem_insert,Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨le,k⟩
    rcases t.eq_empty_or_nonempty with h|⟨a,ha⟩
    · exact .inl h
    · exact .inr ⟨a,le ha,t.erase a,
        ⟨(Finset.erase_subset _ _).trans le,by rw [Finset.card_erase_of_mem ha];omega⟩,
        Finset.insert_erase ha⟩
  · rintro (rfl|⟨a,ha,t,⟨le,h⟩,rfl⟩)
    · simp
    · exact ⟨Finset.insert_subset ha le,(Finset.card_insert_le _ _).trans (Nat.succ_le_succ h)⟩

theorem Can.choices (d : ℕ) (h : Can C s) :
    Can C (fun i => Lax715214Proofs.choices d (s i)) := by
  induction d with
  | zero => exact (Can.empty _).singleton.congr (by simp [choices_zero])
  | succ d ih =>
    refine ((Can.empty _).insert (h.biUnion (f := fun i a =>
      (Lax715214Proofs.choices d (s i)).image (Insert.insert a))
      ((ih.lift _).image (f := fun j t => Insert.insert j.2.val t)
        ((h.member.lift _).insert (ih.lift _).member)))).congr ?_
    intro i
    exact (choices_succ _ _).symm

/-- Iteration over subsets of a known universe requires no separate
size bound for the intermediate sets. -/
theorem Can.subsets {f : I → ℕ → Finset α} (h : Can C n) (univ : Can C s)
    (start : Can C (fun i => f i 0))
    (sub : ∀ i j, j ≤ n i → f i j ⊆ s i)
    (step : Can (C.round n f) (fun a => a.2.val) →
      Can (C.round n f) (fun a => f a.1 a.2) →
      Can (C.round n f) (fun a => f a.1 (a.2.val+1))) :
    Can C (fun i => f i (n i)) := by
  refine h.iterate start ?_ step
  obtain ⟨p,hp⟩ := univ.size
  exact ⟨p * (p + Budget.lit 1)+Budget.lit 1,fun i j hj =>
    (wt_sub (sub i j hj)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul (hp _) (Nat.add_le_add_right (hp _) _)) _)⟩

theorem Can.pow (ha : Can C n) {m : I → ℕ} (hm : Can C m)
    (sa : Small C n) (sm : Small C m) : Can C (fun i => n i ^ m i) := by
  refine hm.iterate (f := fun i j => n i ^ j)
    ((Can.lit C 1).congr (by simp)) ?_ ?_
  · obtain ⟨p,hp⟩ := ((sa.add (Small.lit _ 1)).pow sm).bounded
    refine ⟨p+Budget.lit 1,fun i j hj => Nat.add_le_add_right ?_ 1⟩
    exact ((Nat.pow_le_pow_left (Nat.le_succ (n i)) j).trans
      (Nat.pow_le_pow_right (Nat.zero_lt_succ _) hj)).trans (hp i)
  · intro _ ih
    exact (ih.mul (ha.inRound _ _)).congr (by simp [Nat.pow_succ])

end
end Lax715214Proofs
