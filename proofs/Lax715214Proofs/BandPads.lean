import Lax715214Proofs.BandOwner

namespace Lax715214Proofs.Band

open Finset
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {o q : Owner N} {g h : Guard N} {k j : ℕ}

noncomputable def slotIndex (k : ℕ) := ixNo.symm ⟨k/2%256,by omega⟩
noncomputable def eligible : Finset Ix := insert 0 ((range 256).image fun i => slotIndex (2*i))

theorem eligible_size : eligible.card ≤ 257 := by
  unfold eligible
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply card_image_le.trans
  rw [card_range]

theorem index_mem (k : ℕ) : slotIndex k ∈ eligible := by
  apply mem_insert_of_mem
  refine mem_image.mpr ⟨k/2%256,mem_range.mpr (by omega),?_⟩
  apply ixNo.symm.injective.eq_iff.mpr
  exact Fin.ext (by dsimp only; omega)

noncomputable def allocate (o : Owner N) (k : ℕ) : Guard N :=
  ((groupAt (home o) (start o + k / 512),slotIndex k),decide (k%2 = 1))

noncomputable def pool (D : Spec N) (o : Owner N) :=
  (range (count D o)).image (allocate o)

theorem alloc_bound (h : k < count D o) :
    k/512 < span o ∧ 0 < start o + k/512 ∧ start o + k/512 < 11999 := by
  have := count_bound D o
  have := start_bound o
  omega

theorem alloc_sep (a : k < count D o) (b : j < count D q)
    (e : (allocate o k).1.1 = (allocate q j).1.1) :
    o = q ∧ k/512 = j/512 := by
  have l := alloc_bound a
  have r := alloc_bound b
  have eq := groupAt_inj (r := home o) (s := home q) (i := start o + k/512)
    (j := start q + j/512) (by omega) (by omega) e
  have same := owner_sep l.1 r.1 eq.1 eq.2
  subst q
  exact ⟨rfl,Nat.add_left_cancel eq.2⟩

theorem pool_card (D : Spec N) (o : Owner N) : (pool D o).card = count D o := by
  rw [pool,card_image_of_injOn,card_range]
  intro k hk j hj e
  have a := (alloc_sep (mem_range.mp hk) (mem_range.mp hj)
    (congrArg (fun u : Guard N => u.1.1) e)).2
  simp only [allocate,slotIndex,Prod.mk.injEq,Equiv.apply_eq_iff_eq,Fin.mk.injEq,
    decide_eq_decide] at e
  omega

theorem pool_sep (a : g ∈ pool D o) (b : h ∈ pool D q) (e : g.1.1 = h.1.1) : o = q := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp a
  obtain ⟨j,hj,rfl⟩ := mem_image.mp b
  exact (alloc_sep (mem_range.mp hk) (mem_range.mp hj) e).1

theorem pool_home (a : g ∈ pool D o) : groupRail g.1.1 = home o ∧ ¬SeedGroup g.1.1 := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp a
  have l := alloc_bound (mem_range.mp hk)
  simp only [allocate]
  have lt : start o + k/512 < 12000 := by omega
  refine ⟨groupRail_at _ lt,fun h => ?_⟩
  have e := seed_edge h
  rw [groupAt_val _ lt] at e
  omega

theorem pool_mate {x : Slot N} {a : Bool} (h : (x,a) ∈ pool D o)
    (even : count D o % 2 = 0) (b : Bool) : (x,b) ∈ pool D o := by
  obtain ⟨k,hk,e⟩ := mem_image.mp h
  have ex := congrArg Prod.fst e
  change (allocate o k).1 = x at ex
  rw [← ex]
  have := mem_range.mp hk
  have := b.toNat_le
  refine mem_image.mpr ⟨k/2*2+b.toNat,mem_range.mpr (by omega),?_⟩
  cases b <;> simp only [allocate,slotIndex,Prod.mk.injEq,Bool.toNat_true,Bool.toNat_false,
    Equiv.apply_eq_iff_eq,Fin.mk.injEq,decide_eq_true_eq,decide_eq_false_iff_not]
  all_goals rw [show (k/2*2+_)/512 = k/512 by omega]
  all_goals simp only [true_and]; omega

noncomputable def extras : Owner N → Finset (Guard N)
  | .single s => if s.1 = terminal N then univ.image (fun b => (seed N b,s.2)) else ∅
  | _ => ∅

theorem mem_extras : g ∈ extras o ↔ Seed g.1 ∧ o = .single (terminal N,g.2) := by
  rcases g with ⟨x,b⟩
  rcases o with ⟨p,c⟩|p|t
  · by_cases e : p = terminal N
    · simp [extras,e,seed_iff,eq_comm (a := x),eq_comm (a := c) (b := b)]
      tauto
    · simp [extras,e]
  · simp [extras]
  · simp [extras]

theorem extras_size (o : Owner N) : (extras o).card = bonus o := by
  cases o with
  | single s =>
    simp only [extras,bonus]
    split
    · rw [card_image_of_injective,card_univ,Fintype.card_bool]
      exact fun _ _ e => seed_inj (congrArg (fun z : Guard N => z.1.1) e)
    · rfl
  | shared | choice => rfl

noncomputable def pad (D : Spec N) (o : Owner N) := pool D o ∪ extras o

theorem pad_card (D : Spec N) (o : Owner N) : (pad D o).card = amount D o := by
  have dis : Disjoint (pool D o) (extras o) :=
    disjoint_left.mpr fun _ a b => (pool_home a).2 (mem_extras.mp b).1.1
  rw [pad,card_union_of_disjoint dis,pool_card,extras_size]
  exact (count_bound D o).2

theorem pad_unique (a : g ∈ pad D o) (b : g ∈ pad D q) : o = q := by
  rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b
  · exact pool_sep a b rfl
  · exact ((pool_home a).2 (mem_extras.mp b).1.1).elim
  · exact ((pool_home b).2 (mem_extras.mp a).1.1).elim
  · exact (mem_extras.mp a).2.trans (mem_extras.mp b).2.symm

theorem pad_disjoint (D : Spec N) (ne : o ≠ q) : Disjoint (pad D o) (pad D q) :=
  disjoint_left.mpr fun _ a b => ne (pad_unique a b)

theorem pad_eligible (a : g ∈ pad D o) : g.1.2 ∈ eligible := by
  rcases mem_union.mp a with b|b
  · obtain ⟨k,_,rfl⟩ := mem_image.mp b
    exact index_mem _
  · rw [(mem_extras.mp b).1.2]
    exact mem_insert_self ..

theorem seed_pad {x : Slot N} (s : Seed x) (b : Bool) (D : Spec N) :
    (x,b) ∈ pad D (.single (terminal N,b)) :=
  mem_union_right _ (mem_extras.mpr ⟨s,rfl⟩)

theorem unseeded {g : Guard N} (a : g ∈ pad D o) (h : ¬Seed g.1) : g ∈ pool D o :=
  (mem_union.mp a).resolve_right (fun k => h (mem_extras.mp k).1)

end Lax715214Proofs.Band
