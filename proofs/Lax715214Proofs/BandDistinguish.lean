import Lax715214Proofs.BandGuard

namespace Lax715214Proofs.Band

open Finset
open scoped Classical

variable {N : ℕ} [NeZero N] {X Y : Type}

def Many (p : X → Prop) (n : ℕ) := ∃ s : Finset X, n ≤ s.card ∧ ∀ x ∈ s, p x

theorem Many.sub {p q : X → Prop} {n : ℕ} (h : Many p n) (le : ∀ x, p x → q x) :
    Many q n := by
  obtain ⟨s,a,b⟩ := h
  exact ⟨s,a,fun x hx => le x (b x hx)⟩

theorem Many.remove {p : X → Prop} {n k : ℕ} (h : Many p n) (s : Finset X)
    (small : s.card ≤ k) : Many (fun x => p x ∧ x ∉ s) (n-k) := by
  obtain ⟨t,a,b⟩ := h
  refine ⟨t \ s,?_,fun x hx => ⟨b x (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩⟩
  have := card_le_card_sdiff_add_card (s := t) (t := s)
  omega

theorem many_image {p : X → Prop} {n : ℕ} (s : Finset Y) (f : Y → X)
    (size : n ≤ s.card) (inj : Function.Injective f) (h : ∀ y ∈ s, p (f y)) :
    Many p n := by
  refine ⟨s.image f,by rwa [card_image_of_injective _ inj],?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact h _ hy

theorem many_fibers {p : X → Prop} {n k : ℕ} (s : Finset Y) (key : X → Y)
    (size : n ≤ s.card*k)
    (h : ∀ y ∈ s, Many (fun x => key x = y ∧ p x) k) : Many p n := by
  choose! f a b using h
  refine ⟨s.biUnion f,?_,?_⟩
  · rw [card_biUnion]
    · apply size.trans
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum a
    · intro i hi j hj ne
      apply disjoint_left.mpr
      intro x xi xj
      exact ne ((b i hi x xi).1.symm.trans (b j hj x xj).1)
  · intro x hx
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hx
    exact (b i hi x e).2

def makeGuard (g : Group N) (t : LocalGuard) : Guard N := ((g,t.1),t.2)
omit [NeZero N] in
theorem make_inj (g : Group N) : Function.Injective (makeGuard g) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ e
  simpa [makeGuard] using e

def grp (a : Guard N) := a.1.1

omit [NeZero N] in
theorem row_many (a : Guard N) (g : Group N) (hg : g ∈ five a.1.1) :
    Many (fun w : Guard N => grp w = g ∧ proto a w) 4096 := by
  rcases mem_five.mp hg with s|s
  · choose f hf using fun x => digit_surj (dot a.1.2 x + digit a.2)
    apply many_image (univ : Finset Ix) (fun x => ((g,x),f x))
    · rw [card_univ,indices]
    · intro x y e
      exact congrArg (fun z : Guard N => z.1.2) e
    · exact fun x _ => ⟨rfl,.inl ⟨s,(hf x).symm⟩⟩
  · apply many_image ((univ.filter fun x => dot a.1.2 x = 0) ×ˢ univ)
      (makeGuard g) _ (make_inj g)
    · intro y hy
      exact ⟨rfl,.inr ⟨s,(mem_filter.mp (mem_product.mp hy).1).2⟩⟩
    · rw [card_product,card_univ,Fintype.card_bool]
      have := dot_many a.1.2
      omega

omit [NeZero N] in
theorem proto_close {a b : Guard N} (h : proto a b) : grp b ∈ five (grp a) :=
  mem_five.mpr (h.imp And.left And.left)

theorem row_different {a b : Guard N} (same : grp a = grp b) (diff : a.1 ≠ b.1)
    (g : Group N) (hg : g ∈ five (grp a)) :
    Many (fun w : Guard N => grp w = g ∧ ¬(proto a w ↔ proto b w)) 4096 := by
  have ne : a.1.2 ≠ b.1.2 := fun e => diff (Prod.ext same e)
  have both (u v : Bit) (h : ∀ y : LocalGuard, dot a.1.2 y.1 + u ≠ dot b.1.2 y.1 + v →
      ¬(proto a (makeGuard g y) ↔ proto b (makeGuard g y))) :
      Many (fun w : Guard N => grp w = g ∧ ¬(proto a w ↔ proto b w)) 4096 := by
    apply many_image ((univ.filter fun x => dot a.1.2 x + u ≠ dot b.1.2 x + v) ×ˢ univ)
      (makeGuard g) _ (make_inj g)
    · exact fun y hy => ⟨rfl,h y (mem_filter.mp (mem_product.mp hy).1).2⟩
    · rw [card_product,card_univ,Fintype.card_bool,dot_balance ne]
  change a.1.1 = b.1.1 at same
  rcases mem_five.mp hg with s|s
  · change successive a.1.1 g at s
    apply both (digit a.2) (digit b.2)
    intro y d
    simp only [proto,makeGuard,← same,s,fast_not_slow s,true_and,false_and,or_false]
    exact bit_diff _ _ _ d
  · change solid a.1.1 g at s
    have ns : ¬successive a.1.1 g := fun t => fast_not_slow t s
    apply both 0 0
    intro y d
    simp only [add_zero] at d
    simp only [proto,makeGuard,← same,s,ns,true_and,false_and,false_or]
    exact bit_diff _ _ _ d

theorem proto_different {a b : Guard N} (diff : a.1 ≠ b.1) :
    Many (fun w => ¬(proto a w ↔ proto b w)) 20480 := by
  by_cases e : grp a = grp b
  · exact many_fibers (five (grp a)) grp (by rw [five_size]) (row_different e diff)
  · let s := five (grp a)
    let t := five (grp b)
    have h : 5 ≤ ((s \ t) ∪ (t \ s)).card := by
      have dis : Disjoint (s \ t) (t \ s) :=
        disjoint_left.mpr fun _ x y => (mem_sdiff.mp x).2 (mem_sdiff.mp y).1
      rw [card_union_of_disjoint dis,card_sdiff,card_sdiff,inter_comm t s]
      have sm : (s ∩ t).card ≤ 2 := five_overlap e
      dsimp [s,t] at *
      rw [five_size,five_size]
      omega
    apply many_fibers ((s \ t) ∪ (t \ s)) grp (Nat.mul_le_mul_right 4096 h)
    intro g hg
    rcases mem_union.mp hg with l|r
    · apply (row_many a g (mem_sdiff.mp l).1).sub
      exact fun _ hw => ⟨hw.1,fun k => (mem_sdiff.mp l).2 (hw.1 ▸ proto_close (k.mp hw.2))⟩
    · apply (row_many b g (mem_sdiff.mp r).1).sub
      exact fun _ hw => ⟨hw.1,fun k => (mem_sdiff.mp r).2 (hw.1 ▸ proto_close (k.mpr hw.2))⟩

end Lax715214Proofs.Band
