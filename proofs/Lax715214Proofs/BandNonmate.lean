import Lax715214Proofs.BandForced

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {R U : Rel (Vertex N)}
  {s t w : Signal N} {p q : Pos N}

def CorrectPairs (R : Rel (Vertex N)) :=
  ∀ ⦃s t : Signal N⦄, R (sig s) (sig t) → s.1 = t.1

def signalOwners (s : Signal N) : Finset (Owner N) := {.single s,.shared s.1}

omit [NeZero N] in
theorem owners_disjoint (diff : s.1 ≠ t.1) : Disjoint (signalOwners s) (signalOwners t) := by
  apply disjoint_left.mpr
  intro o ho h
  simp only [signalOwners,mem_insert,mem_singleton] at ho h
  rcases ho with rfl|rfl <;> simp [diff,show s ≠ t from fun e => diff (e ▸ rfl)] at h

theorem signal_support (D : Spec N) (s : Signal N) :
    8195 ≤ (∑ o ∈ signalOwners s, amount D o) + (nbr s.1).card := by
  simpa [signalOwners,amount] using quota_support D s

omit [NeZero N] in
theorem owner_varies (eq : Equivalence R) (r : R (sig s) (sig t)) (diff : s.1 ≠ t.1)
    {o} (mem : o ∈ signalOwners s ∪ signalOwners t) : Varies R (sig s) o := by
  have ne : s ≠ t := fun e => diff (e ▸ rfl)
  simp only [signalOwners,mem_union,mem_insert,mem_singleton] at mem
  rcases mem with (rfl|rfl)|(rfl|rfl)
  · exact ⟨_,_,eq.refl _,r,plain_sig _,plain_sig _,rfl,ne.symm⟩
  · exact ⟨_,_,eq.refl _,r,plain_sig _,plain_sig _,rfl,diff.symm⟩
  · exact ⟨_,_,r,eq.refl _,plain_sig _,plain_sig _,rfl,ne⟩
  · exact ⟨_,_,r,eq.refl _,plain_sig _,plain_sig _,rfl,diff⟩

noncomputable def exclusive (p q : Pos N) : Finset (Pos N) := (nbr p \ nbr q).erase q

omit [NeZero N] in
theorem exclusive_mem {z : Pos N} : z ∈ exclusive p q ↔ z ≠ q ∧ link p z ∧ ¬ link q z := by
  simp [exclusive]

omit [NeZero N] in
theorem exclusive_size (diff : p ≠ q) : (nbr p).card ≤ (exclusive p q).card + 3 := by
  have a := overlap p q diff
  have b := card_sdiff_add_card_inter (nbr p) (nbr q)
  have c := card_le_card_sdiff_add_card (s := nbr p \ nbr q) (t := {q})
  rw [sdiff_singleton_eq_erase,card_singleton] at c
  unfold exclusive
  omega

variable {y : Signal N}

theorem only_two (h : Locked D U) (r : U (sig s) (sig t)) (diff : s.1 ≠ t.1)
    (n : y.1 ≠ s.1) (m : y.1 ≠ t.1) : ¬ U (sig s) (sig y) :=
  fun e => h.no_three r e (fun f => diff (f ▸ rfl))
    (fun f => n (f ▸ rfl)) (fun f => m (f ▸ rfl))

def fringe (s t : Signal N) (x : Vertex N) :=
  ∃ z ∈ exclusive s.1 t.1, x = sig (z,s.2)

theorem fringe_out (h : Locked D U) (r : U (sig s) (sig t)) (diff : s.1 ≠ t.1)
    {x} (a : fringe s t x) : ¬U (sig s) x := by
  obtain ⟨z,hz,rfl⟩ := a
  obtain ⟨n,l,_⟩ := exclusive_mem.mp hz
  exact only_two h r diff (link_ne l).symm n

theorem fringe_pack (h : Locked D U) (shape : CorrectPairs R) (f : Fresh R U (sig s) (sig t))
    (diff : s.1 ≠ t.1) : Pack U (fringe s t) (exclusive s.1 t.1).card := by
  apply pack_range h.eq (exclusive s.1 t.1) (fun z => sig (z,s.2))
  intro i hi j _ r
  exact shape (f.outside (fringe_out h f.new diff ⟨i,hi,rfl⟩) r)

theorem fringe_red (h : Locked D U) (r : U (sig s) (sig t)) (diff : s.1 ≠ t.1)
    {x} (a : fringe s t x) :
    Plain x ∧ mixed (Edge D) U (sig s) x := by
  have out := fringe_out h r diff a
  obtain ⟨z,hz,rfl⟩ := a
  obtain ⟨_,l,n⟩ := exclusive_mem.mp hz
  exact ⟨plain_sig _,mixed_of_diff h.eq (h.eq.refl _) (h.eq.symm r) out
    (fun e => n (e.mp ⟨l,rfl⟩).1)⟩

omit [NeZero N] in
theorem mixed_move {x y z : Vertex N} {E : Rel (Vertex N)}
    (eq : Equivalence U) (r : U x y) (m : mixed E U y z) : mixed E U x z := by
  obtain ⟨n,⟨a,b,c,d,e⟩,⟨f,g,h,i,j⟩⟩ := m
  exact ⟨fun k => n (eq.trans (eq.symm r) k),
    ⟨_,_,eq.trans c (eq.symm r),d,e⟩,⟨_,_,eq.trans h (eq.symm r),i,j⟩⟩

theorem nonmate (h : Locked D U) (shape : CorrectPairs R) (step : merges R U) :
    CorrectPairs U := by
  intro s t r
  by_contra diff
  change s.1 ≠ t.1 at diff
  have f : Fresh R U (sig s) (sig t) := ⟨step,r,fun a => diff (shape a)⟩
  have g : Fresh R U (sig t) (sig s) := ⟨step,h.eq.symm r,fun a => diff (shape a).symm⟩
  have sep : ∀ a b, fringe s t a → fringe t s b → ¬U a b := by
    intro a b ha hb rel
    have old := f.outside (fringe_out h r diff ha) rel
    obtain ⟨i,hi,rfl⟩ := ha
    obtain ⟨j,hj,rfl⟩ := hb
    have e : i = j := shape old
    subst j
    exact (exclusive_mem.mp hi).2.2 (exclusive_mem.mp hj).2.1
  have all := (fringe_pack h shape f diff).add (fringe_pack h shape g diff.symm) h.eq sep
  have cost := pads_plus h (plain_sig s) (signalOwners s ∪ signalOwners t)
    (fun _ x => owner_varies h.eq r diff x)
    (all.sub (by
      rintro x (a|a)
      · exact fringe_red h r diff a
      · obtain ⟨p,m⟩ := fringe_red h g.new diff.symm a
        exact ⟨p,mixed_move h.eq r m⟩))
  rw [sum_union (owners_disjoint diff),threshold] at cost
  have := signal_support D s
  have := signal_support D t
  have := exclusive_size diff
  have := exclusive_size diff.symm
  omega

end Lax715214Proofs.Band
