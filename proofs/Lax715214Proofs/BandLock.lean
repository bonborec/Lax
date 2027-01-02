import Lax715214Proofs.BandPack

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {R U : Rel (Vertex N)}
  {a b : Guard N} {v : Vertex N} {x : Slot N}

def Free (R : Rel (Vertex N)) := ∀ g w, R (gd g) w → w = gd g
def Paired (R : Rel (Vertex N)) (p : Pos N) := R (sig (p,false)) (sig (p,true))

omit [NeZero N] in
theorem Free.plain (h : Free R) (eq : Equivalence R) {v w} (r : R v w) (hv : Plain v) :
    Plain w := by
  rintro g rfl
  exact hv g (h g v (eq.symm r))

omit [NeZero N] in
theorem Free.apart (h : Free R) (eq : Equivalence R) {v} (hv : Plain v) (a : Guard N) :
    ¬ R v (gd a) := fun r => hv a (h _ _ (eq.symm r))

omit [NeZero N] in
theorem Free.distinct (h : Free R) (r : R (gd a) (gd b)) : a = b :=
  Node.gd.inj (h a _ r).symm

omit [NeZero N] in
theorem Free.guard_outside (free : Free R) (eq : Equivalence R) (f : Fresh R U (gd a) v)
    (b : Guard N) (ne : a ≠ b) (other : v ≠ gd b) : ¬U (gd a) (gd b) := by
  intro u
  rcases f.classify eq _ u with h|h
  · exact ne (free.distinct h)
  · exact other (free _ _ (eq.symm h))

theorem first_cost {k : ℕ} (free : Free R) (eq : Equivalence R) (f : Fresh R U (gd a) v)
    (safe : Fits (Edge D) U threshold)
    (many : Many (fun g => a ≠ g ∧ v ≠ gd g ∧ ¬(Edge D (gd a) (gd g) ↔ Edge D v (gd g))) k) :
    k ≤ threshold := by
  obtain ⟨s,size,h⟩ := many
  have eu := join_eqv f.step eq
  have ne (g) (hg : g ∈ s) := free.guard_outside eq f _ (h g hg).1 (h g hg).2.1
  apply size.trans
  apply (safe (gd a)).lower eu s gd
  · intro g hg
    exact mixed_of_diff eu (eu.refl _) (eu.symm f.new) (ne g hg) (h g hg).2.2
  · intro g hg t _ gt
    exact free.distinct (f.outside (ne g hg) gt)

theorem first_slot (free : Free R) (eq : Equivalence R) (f : Fresh R U (gd a) v)
    (safe : Fits (Edge D) U threshold) :
    ∃ x : Slot N, Fresh R U (gd (x,false)) (gd (x,true)) := by
  by_cases plain : Plain v
  · have too : 17870 ≤ threshold := by
      apply first_cost free eq f safe
      apply (nonpad_neighbors a eligible eligible_size).sub
      rintro g ⟨ne,e,not⟩
      refine ⟨fun h => ne (congrArg Prod.fst h),plain _,fun m => ?_⟩
      obtain ⟨o,k,_⟩ := (plain_gd D _ plain).mp (m.mp e)
      exact not (pad_eligible k)
    exact (by decide : ¬17870 ≤ threshold) too |>.elim
  unfold Plain at plain
  push Not at plain
  obtain ⟨b,rfl⟩ := plain
  have same : a.1 = b.1 := by
    by_contra diff
    have too : 20472 ≤ threshold := by
      apply first_cost free eq f safe
      apply (guard_differences diff).sub
      rintro g ⟨n,m,d⟩
      exact ⟨fun e => n (congrArg Prod.fst e),fun e => m (congrArg Prod.fst (Node.gd.inj e)),d⟩
    exact (by decide : ¬20472 ≤ threshold) too
  obtain ⟨x,c⟩ := a
  obtain ⟨y,d⟩ := b
  change x = y at same
  subst y
  have eu := join_eqv f.step eq
  refine ⟨x,?_⟩
  cases c <;> cases d
  · exact (f.old (eq.refl _)).elim
  · exact f
  · exact ⟨f.step,eu.symm f.new,fun e => f.old (eq.symm e)⟩
  · exact (f.old (eq.refl _)).elim

omit [NeZero N] in
theorem slot_apart (free : Free R) (eq : Equivalence R)
    (f : Fresh R U (gd (x,false)) (gd (x,true))) (ne : a.1 ≠ x) :
    ¬U (gd (x,false)) (gd a) :=
  free.guard_outside eq f _ (fun h => ne (congrArg Prod.fst h.symm))
    (fun h => ne (congrArg Prod.fst (Node.gd.inj h.symm)))

omit [NeZero N] in
theorem slot_plain (free : Free R) (eq : Equivalence R)
    (f : Fresh R U (gd (x,false)) (gd (x,true))) (h : Plain v) :
    ¬U (gd (x,false)) v := by
  intro u
  rcases f.classify eq _ u with r|r <;> exact h _ (free _ _ r)

def guardRed (D : Spec N) (U : Rel (Vertex N)) (x : Slot N) (v : Vertex N) :=
  mixed (Edge D) U (gd (x,false)) v ∧ ∃ g : Guard N, v = gd g ∧ g.1 ≠ x

theorem matching_cost (D : Spec N) (free : Free R) (eq : Equivalence R)
    (f : Fresh R U (gd (x,false)) (gd (x,true))) :
    Pack U (guardRed D U x) ((matched x).card * 2) := by
  have eu := join_eqv f.step eq
  let s := matched x ×ˢ (univ : Finset Bool)
  have size : s.card = (matched x).card * 2 := by rw [show s = _ from rfl,card_product,card_univ,Fintype.card_bool]
  have hp (g : Guard N) (hg : g ∈ s) := mem_matched.mp (mem_product.mp hg).1
  have ne (g : Guard N) (hg : g ∈ s) : g.1 ≠ x :=
    fun e => successive_ne (hp g hg).1 (congrArg Prod.fst e.symm)
  rw [← size]
  apply pack_image eu s gd
  · intro g hg
    exact ⟨mixed_of_diff eu (eu.refl _) (eu.symm f.new) (slot_apart free eq f (ne g hg))
      (guard_split (hp g hg) _),g,rfl,ne g hg⟩
  · intro g hg t _ gt
    exact free.distinct (f.outside (slot_apart free eq f (ne g hg)) gt)

theorem seed_cost (D : Spec N) (free : Free R) (eq : Equivalence R)
    (f : Fresh R U (gd (x,false)) (gd (x,true))) (hs : Seed x)
    (np : ¬Paired R (terminal N)) :
    Pack U (fun v => mixed (Edge D) U (gd (x,false)) v ∧ Plain v) 2 := by
  have eu := join_eqv f.step eq
  rw [show 2 = (univ : Finset Bool).card by simp]
  apply pack_image eu univ (fun b => sig (terminal N,b))
  · intro b _
    refine ⟨mixed_of_diff eu (eu.refl _) (eu.symm f.new) (slot_plain free eq f (plain_sig _)) ?_,plain_sig _⟩
    rw [gd_pad (seed_pad hs false D) (plain_sig _),gd_pad (seed_pad hs true D) (plain_sig _)]
    cases b <;> simp [serves]
  · intro a _ b _ r
    have old := f.outside (slot_plain free eq f (plain_sig _)) r
    cases a <;> cases b
    · rfl
    · exact (np old).elim
    · exact (np (eq.symm old)).elim
    · rfl

theorem release (free : Free R) (eq : Equivalence R) (step : merges R U)
    (safe : Fits (Edge D) U threshold) (breaks : ¬ Free U) :
    Paired R (terminal N) := by
  unfold Free at breaks
  push Not at breaks
  obtain ⟨a,v,r,n⟩ := breaks
  obtain ⟨x,f⟩ := first_slot free eq ⟨step,r,fun h => n (free _ _ h)⟩ safe
  have eu := join_eqv step eq
  have guards := matching_cost D free eq f
  by_contra np
  have too : 16384 ≤ threshold := by
    by_cases h : Seed x
    · have extra := seed_cost D free eq f h np
      have sep : ∀ u v, guardRed D U x u →
          mixed (Edge D) U (gd (x,false)) v ∧ Plain v → ¬ U u v := by
        rintro _ v ⟨_,g,rfl,ne⟩ ⟨_,p⟩ r
        exact p _ (free _ _ (f.outside (slot_apart free eq f ne) r))
      have all := (guards.add extra eu sep).sub
        (q := mixed (Edge D) U (gd (x,false))) (fun _ t => t.elim And.left And.left)
      rw [matched_seed h] at all
      exact all.le eu (safe _)
    · rw [matched_normal h,around_size] at guards
      exact (guards.sub (fun _ t => t.1)).le eu (safe _)
  exact (by decide : ¬16384 ≤ threshold) too

end Lax715214Proofs.Band
