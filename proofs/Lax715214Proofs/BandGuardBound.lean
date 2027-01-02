import Lax715214Proofs.BandSignalBound

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {R : Rel (Vertex N)} {ρ : Var N → Bool}

def groupOrd (D : Spec N) (g : Group N) (v : Vertex N) :=
  ∃ h : Guard N, h.1.1 = g ∧ attached D h v

theorem cap_groupOrd (eq : Equivalence R) (D : Spec N) (g : Group N) :
    Cap R (groupOrd D g) 3 := by
  by_cases sg : SeedGroup g
  · have a := cap_direct eq univ (fun b => sig (terminal N,b))
    rw [card_univ,Fintype.card_bool] at a
    apply (a.weaken (by decide : 2 ≤ 3)).sub
    rintro v ⟨h,rfl,o,m,s⟩
    rw [(seed_group_pad m sg).2] at s
    cases v with
    | sig y => exact ⟨_,mem_univ _,congrArg Node.sig s⟩
    | _ => contradiction
  by_cases ex : ∃ v, groupOrd D g v
  · obtain ⟨_,a,ha,o,m,_⟩ := ex
    have common (v) (h : groupOrd D g v) : serves o v := by
      obtain ⟨b,hb,q,n,s⟩ := h
      have e := pool_sep (unseeded m (fun k => sg (ha ▸ k.1)))
        (unseeded n (fun k => sg (hb ▸ k.1))) (ha.trans hb.symm)
      exact e.symm ▸ s
    cases o with
    | single s =>
      apply Cap.weaken _ (by decide : 1 ≤ 3)
      apply cap_one (sig s)
      intro v h
      have e := common v h
      cases v with
      | sig y => change y = s at e; rw [e]; exact eq.refl _
      | _ => contradiction
    | shared p =>
      have a := cap_direct eq univ (fun b => sig (p,b))
      rw [card_univ,Fintype.card_bool] at a
      apply (a.weaken (by decide : 2 ≤ 3)).sub
      intro v h
      have e := common v h
      cases v with
      | sig y => exact ⟨y.2,mem_univ _,congrArg Node.sig (Prod.ext e rfl)⟩
      | _ => contradiction
    | choice t =>
      have a := cap_direct eq univ (fun b => tri (t.1,b))
      rw [card_univ,Fintype.card_option,Fintype.card_bool] at a
      apply a.sub
      intro v h
      have e := common v h
      cases v with
      | tri y => exact ⟨y.2,mem_univ _,congrArg Node.tri (Prod.ext e.1 rfl)⟩
      | _ => contradiction
  · exact cap_empty (fun v h => ex ⟨v,h⟩)

def slotOrd (D : Spec N) (x : Slot N) (v : Vertex N) :=
  ∃ a : Guard N, a.1 = x ∧ attached D a v

theorem cap_slotOrd (eq : Equivalence R) (D : Spec N) (x : Slot N) :
    Cap R (slotOrd D x) 3 := by
  apply (cap_groupOrd eq D x.1).sub
  rintro v ⟨a,rfl,e⟩
  exact ⟨a,rfl,e⟩

theorem cap_slotSeed (eq : Equivalence R) (endPair : Paired R (terminal N))
    (D : Spec N) {x : Slot N} (s : Seed x) : Cap R (slotOrd D x) 1 := by
  apply cap_one (sig (terminal N,false))
  rintro v ⟨a,rfl,o,m,e⟩
  rw [(seed_group_pad m s.1).2] at e
  cases v with
  | sig t =>
    change t = (terminal N,a.2) at e
    subst t
    cases a.2
    · exact eq.refl _
    · exact eq.symm endPair
  | _ => contradiction

theorem cap_slotClear (D : Spec N) {x : Slot N} (s : SeedGroup x.1) (ns : ¬Seed x) :
    Cap R (slotOrd D x) 0 := by
  apply cap_empty
  rintro _ ⟨a,rfl,o,m,_⟩
  exact ns (seed_group_pad m s).1

def Joined (R : Rel (Vertex N)) (x : Slot N) := R (gd (x,false)) (gd (x,true))

omit [NeZero N] in
theorem Joined.bits {a b : Guard N} (h : Joined R a.1) (eq : Equivalence R) (e : a.1 = b.1) :
    R (gd a) (gd b) := by
  rcases a with ⟨x,_|_⟩ <;> rcases b with ⟨y,_|_⟩ <;> change x = y at e <;> subst y
  · exact eq.refl _
  · exact h
  · exact eq.symm h
  · exact eq.refl _

omit [NeZero N] in
theorem joined_of (eq : Equivalence R) {a b : Guard N} (same : a.1 = b.1)
    (ne : a ≠ b) (h : R (gd a) (gd b)) : Joined R a.1 := by
  rcases a with ⟨x,_|_⟩ <;> rcases b with ⟨y,_|_⟩ <;> change x = y at same <;> subst y
  · contradiction
  · exact h
  · exact eq.symm h
  · contradiction

theorem cross_partners (c : Control ρ R) (fine : Fine R) {a b : Guard N}
    (e : Crosses (Edge D) R (gd a) (gd b)) : partners a.1 b.1 := by
  by_contra n
  apply e.impossible
  intro u v r s
  obtain ⟨x,rfl⟩ := c.guard _ _ r
  obtain ⟨y,rfl⟩ := c.guard _ _ s
  have h := (guard_homogeneous n a.2 b.2 x.2 y.2).mp e.edge
  rw [fine r,fine s] at h
  exact h

theorem cross_joined (c : Control ρ R) (fine : Fine R) {a b : Guard N}
    (e : Crosses (Edge D) R (gd a) (gd b)) (na : ¬Joined R a.1) : Joined R b.1 := by
  obtain ⟨u,v,r,s,no⟩ := e.miss
  obtain ⟨x,rfl⟩ := c.guard _ _ r
  obtain ⟨y,rfl⟩ := c.guard _ _ s
  have ax : a = x := by by_contra n; exact na (joined_of c.eq (fine r) n r)
  apply joined_of c.eq (fine s) _ s
  intro h
  subst x y
  exact no e.edge

def along (s : Finset (Slot N)) (v : Vertex N) := ∃ g : Guard N, g.1 ∈ s ∧ v = gd g

omit [NeZero N] in
theorem cap_along (eq : Equivalence R) (s : Finset (Slot N)) : Cap R (along s) (s.card * 2) := by
  have b := cap_direct eq (s ×ˢ (univ : Finset Bool)) gd
  rw [card_product,card_univ,Fintype.card_bool] at b
  apply b.sub
  rintro _ ⟨a,m,rfl⟩
  exact ⟨a,mem_product.mpr ⟨m,mem_univ _⟩,rfl⟩

omit [NeZero N] in
theorem cap_joined (eq : Equivalence R) (s : Finset (Slot N)) :
    Cap R (fun v => ∃ a : Guard N, a.1 ∈ s ∧ Joined R a.1 ∧ v = gd a) s.card := by
  apply cap_image s (fun x => gd (x,false))
  rintro _ ⟨a,m,h,rfl⟩
  exact ⟨a.1,m,h.bits eq rfl⟩

end Lax715214Proofs.Band
