import Lax715214Proofs.BandGuardBound

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {R : Rel (Vertex N)} {ρ : Var N → Bool} {x : Slot N}

def Credit (R : Rel (Vertex N)) (x : Slot N) (k : ℕ) :=
  ∃ s ⊆ matched x, k ≤ s.card ∧ ∀ y ∈ s, Joined R y

def Paid (R : Rel (Vertex N)) :=
  ∀ x, Joined R x → (Seed x ∧ Paired R (terminal N)) ∨
    (SeedGroup x.1 ∧ ¬Seed x ∧ Credit R x 1) ∨ (¬SeedGroup x.1 ∧ Credit R x 4096)

omit [NeZero N] in
theorem discount {k : ℕ} (eq : Equivalence R) (h : Credit R x k) :
    Cap R (along (matched x)) ((matched x).card * 2 - k) := by
  obtain ⟨s,sub,size,paid⟩ := h
  have b := (cap_joined eq s).add (cap_along eq (matched x \ s))
  have sz := card_sdiff_add_card_eq_card sub
  apply (b.weaken (l := (matched x).card * 2 - k) (by omega)).sub
  rintro _ ⟨a,m,rfl⟩
  by_cases e : a.1 ∈ s
  · exact .inl ⟨a,e,paid _ e,rfl⟩
  · exact .inr ⟨a,mem_sdiff.mpr ⟨m,e⟩,rfl⟩

theorem slot_cost (eq : Equivalence R) (D : Spec N) (ready : Paid R)
    (j : Joined R x) :
    Cap R (fun v => slotOrd D x v ∨ along (matched x) v) threshold := by
  rcases ready x j with ⟨hs,hp⟩ | ⟨sg,ns,h⟩ | ⟨ng,h⟩
  · have c := (cap_slotSeed eq hp D hs).add (cap_along eq (matched x))
    rw [matched_seed hs] at c
    exact c.weaken (l := threshold) (by decide)
  · have c := (cap_slotClear D sg ns).add (discount eq h)
    rw [matched_normal ns] at c ⊢
    rw [around_size] at c
    exact c.weaken (l := threshold) (by decide)
  · have c := (cap_slotOrd eq D x).add (discount eq h)
    rw [matched_normal (fun s => ng s.1)] at c ⊢
    rw [around_size] at c
    exact c.weaken (l := threshold) (by decide)

theorem gd_cost (c : Control ρ R) (fine : Fine R) (ready : Paid R) (D : Spec N) (a : Guard N) :
    Cap R (mixed (Edge D) R (gd a)) threshold := by
  by_cases j : Joined R a.1
  · apply (slot_cost c.eq D ready j).red_direct c.eq
    intro u v r e
    obtain ⟨b,rfl⟩ := c.guard _ _ r
    have same := fine r
    cases v with
    | sig s => exact .inl ⟨b,same.symm,e.edge⟩
    | tri t => exact .inl ⟨b,same.symm,e.edge⟩
    | gd g =>
      have m := cross_partners c fine e
      exact .inr ⟨_,mem_matched.mpr (same.symm ▸ m),rfl⟩
  · have bound := (cap_slotOrd c.eq D a.1).add (cap_joined c.eq (around a.1))
    rw [around_size] at bound
    apply (bound.weaken (by decide : 3 + 8192 ≤ threshold)).red_direct c.eq
    intro u v r e
    obtain ⟨b,rfl⟩ := c.guard _ _ r
    have same := fine r
    have ab : a = b := by by_contra n; exact j (joined_of c.eq same n r)
    subst b
    cases v with
    | sig s => exact .inl ⟨a,rfl,e.edge⟩
    | tri t => exact .inl ⟨a,rfl,e.edge⟩
    | gd g =>
      have m := cross_partners c fine e
      exact .inr ⟨g,mem_around.mpr m.1,cross_joined c fine e j,rfl⟩

/-- All the local estimates up to and including the last slot merge. -/
theorem early_safe (c : Control ρ R) (sat : Sat D ρ) (fine : Fine R) (ready : Paid R)
    (order : ∀ p : Pos N, Paired R p → Done ρ R ∧ ∀ q ∈ prev p, Paired R q) :
    Fits (Edge D) R threshold := by
  rintro (s|t|a)
  · by_cases j : Paired R s.1
    · exact tested_bound c sat fine (order _ j).1 s (order _ j).2
    · exact single_bound c D s j
  · exact triple_bound c (.inl fine) D t
  · exact gd_cost c fine ready D a

theorem late_safe (c : Control ρ R) (whole : Whole R)
    (guards : ∀ a : Guard N, Cap R (mixed (Edge D) R (gd a)) threshold) :
    Fits (Edge D) R threshold := by
  rintro (s|t|a)
  · exact late_signal_bound c whole D s
  · exact triple_bound c (.inr whole) D t
  · exact guards a

end Lax715214Proofs.Band
