import Lax715214Proofs.BandEarly

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {R : Rel (Vertex N)} {ρ : Var N → Bool}

def halfKey (a : Guard N) := (a.1.1,base a.1.2)
def halved (ρ : Var N → Bool) := tags Prod.fst (key ρ) halfKey
def grouped (ρ : Var N → Bool) := tags Prod.fst (key ρ) (fun a => a.1.1)

theorem half_distinct {x y : Ix} (e : base x = base y) (a : x 0 = 1) (b : y 0 = 1) : x = y := by
  rcases base_eq e with h|h
  · exact h
  · have := congrFun h 0
    simp [toggle,a,b,bit_self] at this

theorem half_solid (c : Control ρ R) (whole : Whole R)
    (half : Ref R (halved ρ)) {a b : Guard N}
    (e : Crosses (Edge D) R (gd a) (gd b)) (s : solid a.1.1 b.1.1) :
    ∃ t : Guard N, R (gd b) (gd t) ∧ t.1.1 = b.1.1 ∧ t.1.2 0 = 1 := by
  by_contra no
  have hk {x y : Guard N} (r : R (gd x) (gd y)) :
      x.1.1 = y.1.1 ∧ base x.1.2 = base y.1.2 :=
    Prod.mk.inj (Node.gd.inj (half r))
  have zero (t : Guard N) (r : R (gd b) (gd t)) : t.1.2 0 = 0 :=
    (bit_cases _).resolve_right (fun k => no ⟨t,r,(hk r).1.symm,k⟩)
  have z := zero b (c.eq.refl _)
  have edge : guardEdge a b := e.edge
  have d : dot a.1.2 b.1.2 = 0 := by
    rcases edge with h|h
    · exact (fast_not_slow h.1.1 s).elim
    · exact h.2.2
  apply e.impossible
  intro u v r t
  obtain ⟨i,rfl⟩ := c.guard _ _ r
  obtain ⟨j,rfl⟩ := c.guard _ _ t
  have g : b.1.2 = j.1.2 := by
    simpa [base,z,zero j t] using (hk t).2
  refine Or.inr ⟨fun h => e.ne (c.eq.trans r (c.eq.trans (whole.bits c.eq h) (c.eq.symm t))),
    by rw [← (hk r).1,← (hk t).1]; exact s,?_⟩
  rw [← g]
  rcases base_eq (hk r).2.symm with k|k <;> simp [k,z,d]

def GuardIn (s : Finset (Group N)) (v : Vertex N) :=
  ∃ a : Guard N, a.1.1 ∈ s ∧ v = gd a

def GuardOdd (s : Finset (Group N)) (v : Vertex N) :=
  ∃ a : Guard N, (a.1.1 ∈ s ∧ a.1.2 0 = 1) ∧ v = gd a

omit [NeZero N] in
theorem cap_in (eq : Equivalence R) (whole : Whole R) (s : Finset (Group N)) :
    Cap R (GuardIn s) (s.card * 4096) := by
  let t := s ×ˢ (univ : Finset Ix)
  have size : t.card = s.card * 4096 := by simp [t]
  rw [← size]
  apply cap_index t Prod.fst gd (fun a => a.1.1 ∈ s)
  · exact fun _ h => mem_product.mpr ⟨h,mem_univ _⟩
  · exact fun _ _ _ _ e => whole.bits eq e

omit [NeZero N] in
theorem cap_base (eq : Equivalence R) (whole : Whole R) (s : Finset (Group N)) :
    Cap R (GuardOdd s) (s.card * 2048) := by
  let t := s ×ˢ (univ.filter fun i : Ix => i 0 = 0)
  have size : t.card = s.card * 2048 := by rw [show t = _ from rfl,card_product,base_size]
  rw [← size]
  apply cap_index t halfKey gd (fun a => a.1.1 ∈ s ∧ a.1.2 0 = 1)
  · exact fun a h => mem_product.mpr ⟨h.1,mem_filter.mpr ⟨mem_univ _,base_zero _⟩⟩
  · intro a b ha hb e
    have same := Prod.mk.inj e
    exact whole.bits eq (Prod.ext same.1 (half_distinct same.2 ha.2 hb.2))

omit [NeZero N] in
theorem cap_halved (le : Ref (halved ρ) R) (s : Finset (Group N)) :
    Cap R (GuardIn s) (s.card * 2048) := by
  let t := s ×ˢ (univ.filter fun i : Ix => i 0 = 0)
  have size : t.card = s.card * 2048 := by rw [show t = _ from rfl,card_product,base_size]
  rw [← size]
  apply cap_index t halfKey gd (fun a => a.1.1 ∈ s)
  · exact fun a h => mem_product.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,base_zero _⟩⟩
  · exact fun _ _ _ _ e => le (congrArg Node.gd e)

theorem halve_run (D : Spec N) (ρ : Var N → Bool) :
    Run (Edge D) threshold (slotted ρ) (halved ρ) := by
  have sub : Ref (slotted ρ) (halved ρ) :=
    tag_ref (fun _ _ h => h) (fun _ _ h => h)
      (fun a b e => congrArg (fun x : Slot N => (x.1,base x.2)) e)
  apply run_between (tags_eqv ..) (tags_eqv ..) sub
  intro r eq low high
  have c := control_of eq high
  have whole : Whole r := fun _ => low rfl
  apply late_safe c whole
  intro a
  have both := ((cap_groupOrd eq D a.1.1).add (cap_in eq whole (fast a.1.1))).add
    (cap_base eq whole (slow a.1.1))
  rw [fast_size,slow_size] at both
  apply (both.weaken (l := threshold) (by decide)).red eq
  intro u v h e
  obtain ⟨b,rfl⟩ := c.guard _ _ h
  have same : a.1.1 = b.1.1 := (Prod.mk.inj (Node.gd.inj (high h))).1
  cases v with
  | sig s => exact ⟨_,eq.refl _,.inl (.inl ⟨b,same.symm,e.edge⟩)⟩
  | tri t => exact ⟨_,eq.refl _,.inl (.inl ⟨b,same.symm,e.edge⟩)⟩
  | gd g =>
    rcases mem_five.mp (guard_close e.edge) with near|solid
    · exact ⟨_,eq.refl _,.inl (.inr ⟨g,mem_fast.mpr (same.symm ▸ near),rfl⟩)⟩
    · obtain ⟨w,rw,gw,odd⟩ := half_solid c whole high e solid
      exact ⟨_,rw,.inr ⟨w,⟨by rw [same,gw]; exact mem_slow.mpr solid,odd⟩,rfl⟩⟩

theorem group_run (D : Spec N) (ρ : Var N → Bool) :
    Run (Edge D) threshold (halved ρ) (grouped ρ) := by
  have sub : Ref (halved ρ) (grouped ρ) :=
    tag_ref (fun _ _ h => h) (fun _ _ h => h) (fun _ _ e => (Prod.mk.inj e).1)
  apply run_between (tags_eqv ..) (tags_eqv ..) sub
  intro r eq low high
  have c := control_of eq high
  apply late_safe c (fun _ => low rfl)
  intro a
  have both := (cap_groupOrd eq D a.1.1).add (cap_halved low (five a.1.1))
  rw [five_size] at both
  apply (both.weaken (l := threshold) (by decide)).support eq
  intro u v h e
  obtain ⟨b,rfl⟩ := c.guard _ _ h
  have same : a.1.1 = b.1.1 := Node.gd.inj (high h)
  cases v with
  | sig s => exact .inl ⟨b,same.symm,e⟩
  | tri t => exact .inl ⟨b,same.symm,e⟩
  | gd g => exact .inr ⟨g,by rw [same]; exact guard_close e,rfl⟩

end Lax715214Proofs.Band
