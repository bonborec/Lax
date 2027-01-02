import Lax715214Proofs.BandNonmate

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {R : Rel (Vertex N)} {x : Pos N} {i : Layer N}

def Chosen (R : Rel (Vertex N)) (z : Var N) (b : Bool) :=
  R (tri (z,none)) (tri (z,some b))

def Hit (R : Rel (Vertex N)) (l : Lit N) := Chosen R l.1 l.2.2

structure Test (D : Spec N) (R : Rel (Vertex N)) (x : Pos N)  : Prop extends Locked D R where
  shape : CorrectPairs R
  pair : Paired R x

omit [NeZero N] in
theorem pair_bits (eq : Equivalence R) {p : Pos N} (h : ¬ Paired R p)
    {a b : Bool} (r : R (sig (p,a)) (sig (p,b))) : a = b := by
  cases a <;> cases b
  · rfl
  · exact (h r).elim
  · exact (h (eq.symm r)).elim
  · rfl

theorem Test.cost (h : Test D R x) {k : ℕ}
    (other : Pack R (fun y => Plain y ∧ mixed (Edge D) R (sig (x,false)) y) k) :
    pads D x.1 + k ≤ threshold := by
  let O : Finset (Owner N) := {.single (x,false),.single (x,true)}
  have v : ∀ o ∈ O, Varies R (sig (x,false)) o := by
    intro o ho
    rcases mem_insert.mp ho with rfl|e
    · exact ⟨_,_,h.eq.refl _,h.pair,plain_sig _,plain_sig _,rfl,by simp [serves]⟩
    · rw [mem_singleton.mp e]
      exact ⟨_,_,h.pair,h.eq.refl _,plain_sig _,plain_sig _,rfl,by simp [serves]⟩
  have b := pads_plus h.toLocked (plain_sig (x,false)) O v other
  simp only [O,sum_insert (by simp : Owner.single (x,false) ∉ ({.single (x,true)} : Finset (Owner N))),
    sum_singleton,amount,quota_sum] at b
  exact b

theorem Test.link_red (h : Test D R x) {y : Pos N} (l : link x y) (b : Bool) :
    Plain (sig (y,b)) ∧ mixed (Edge D) R (sig (x,false)) (sig (y,b)) := by
  refine ⟨plain_sig _,mixed_of_diff h.eq (h.eq.refl _) (h.eq.symm h.pair)
    (fun r => link_ne l (h.shape r)) ?_⟩
  cases b <;> simp [Edge,l]

theorem Test.two (h : Test D R x) (s : Finset (Pos N))
    (none : ∀ y ∈ s, ¬Paired R y) :
    Pack R (fun v => ∃ a ∈ s ×ˢ (univ : Finset Bool), v = sig a) (s.card * 2) := by
  rw [← Fintype.card_bool,← card_univ,← card_product]
  apply pack_range h.eq
  rintro ⟨p,a⟩ hp ⟨q,b⟩ _ r
  have e : p = q := h.shape r
  subst q
  exact Prod.ext rfl (pair_bits h.eq (none p (mem_product.mp hp).1) r)

theorem Test.prior (h : Test D R x) (pos : 0 < x.1.val) :
    ∃ y ∈ nbr x, Paired R y := by
  by_contra! no
  have cost := h.cost ((h.two (nbr x) no).sub (by
    rintro _ ⟨⟨y,b⟩,m,rfl⟩
    exact h.link_red (in_nbr.mp (mem_product.mp m).1) b))
  rw [nbr_size] at cost
  have bal := pad_exact D x.1
  have small := D.small x.1
  have prevEq : before x.1 = 13 := by simp [before,pos.ne',trackDegree]
  unfold clauseCost at bal
  split at bal <;> omega

theorem Test.neighbors (h : Test D R x) (no : ∀ y ∈ next x, ¬Paired R y) :
    Pack R (fun v => ∃ s : Signal N, v = sig s ∧ link x s.1) (before x.1 + 2 * after x.1) := by
  have a := pack_range h.eq (prev x) (fun y => sig (y,false))
    (fun _ _ _ _ e => h.shape e)
  have b := h.two (next x) no
  have c := a.add b h.eq (by
    rintro _ _ ⟨y,hy,rfl⟩ ⟨⟨z,k⟩,hz,rfl⟩ r
    have e : y = z := h.shape r
    exact disjoint_left.mp (no_both x) (e ▸ hy) (mem_product.mp hz).1)
  rw [prev_size,next_size,Nat.mul_comm] at c
  apply c.sub
  rintro _ (⟨y,hy,rfl⟩|⟨⟨y,b⟩,m,rfl⟩)
  · exact ⟨_,rfl,.inr (in_prev.mp hy)⟩
  · exact ⟨_,rfl,.inl (in_next.mp (mem_product.mp m).1)⟩

def target (l : Lit N) (b : Bool) : Triple N := (l.1,if b then some l.2.2 else none)

omit [NeZero N] in
theorem targeted (l : Lit N) (b : Bool) : designates l (target l b) :=
  ⟨rfl,by cases b <;> simp [target]⟩

omit [NeZero N] in
theorem test_iff {l : Lit N} (m : l ∈ D.clause x.1) {t : Triple N} (a : designates l t)
    (b : Bool) : testEdge D (x,b) t ↔ b = l.2.1 := by
  constructor
  · rintro ⟨q,hq,e,h⟩
    rwa [D.distinct _ _ hq _ m (h.1.symm.trans a.1)] at e
  · exact fun h => ⟨l,m,h,a⟩

theorem Test.literal (h : Test D R x) {l : Lit N} (m : l ∈ D.clause x.1) (b : Bool) :
    Plain (tri (target l b)) ∧ mixed (Edge D) R (sig (x,false)) (tri (target l b)) := by
  refine ⟨plain_tri _,mixed_of_diff h.eq (h.eq.refl _) (h.eq.symm h.pair)
    (h.toLocked.cross _ _) ?_⟩
  simp only [Edge,test_iff m (targeted l b)]
  cases l.2.1 <;> simp

theorem Test.clause (h : Test D R x) (no : ∀ y ∈ next x, ¬Paired R y)
    (non : (D.clause x.1).Nonempty) : ∃ l ∈ D.clause x.1, Hit R l := by
  by_contra! fail
  let s := D.clause x.1 ×ˢ (univ : Finset Bool)
  have distinct : ∀ a ∈ s, ∀ b ∈ s, R (tri (target a.1 a.2)) (tri (target b.1 b.2)) → a = b := by
    rintro ⟨a,u⟩ ha ⟨b,v⟩ hb r
    have ma := (mem_product.mp ha).1
    have e := D.distinct _ a ma b (mem_product.mp hb).1 (h.toLocked.tri_eq r)
    subst b
    cases u <;> cases v
    · rfl
    · exact (fail a ma r).elim
    · exact (fail a ma (h.eq.symm r)).elim
    · rfl
  have c := pack_range h.eq s (fun a => tri (target a.1 a.2)) distinct
  have both := (h.neighbors no).add c h.eq (by
    rintro _ _ ⟨_,rfl,_⟩ ⟨_,_,rfl⟩
    exact h.toLocked.cross _ _)
  have low := h.cost (both.sub (by
    rintro _ (⟨⟨y,b⟩,rfl,e⟩ | ⟨⟨l,b⟩,hl,rfl⟩)
    · exact h.link_red e b
    · exact h.literal (mem_product.mp hl).1 b))
  dsimp only [s] at low
  rw [card_product,card_univ,Fintype.card_bool] at low
  have exactCost := pad_exact D x.1
  have pos := card_pos.mpr non
  rw [clauseCost,if_neg pos.ne'] at exactCost
  omega

end Lax715214Proofs.Band
