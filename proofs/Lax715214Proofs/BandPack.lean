import Lax715214Proofs.BandGraph
import Lax715214Proofs.BandSeparation

namespace Lax715214Proofs.Band

open Lax528502Proofs.SequenceRelations Finset
open scoped Classical

variable {V X : Type} {E R U : Rel V} {x y u v : V} {k d l : ℕ} {p q : V → Prop}

/-- A matching lower bound on the number of classes. -/
def Pack (R : Rel V) (p : V → Prop) (k : ℕ) :=
  ∃ s : Finset V, k ≤ s.card ∧ (∀ x ∈ s, p x) ∧ ∀ x ∈ s, ∀ y ∈ s, R x y → x = y

theorem Pack.le (h : Pack R p k) (eq : Equivalence R) (bound : Cap R p d) : k ≤ d := by
  obtain ⟨s,a,b,c⟩ := h
  exact a.trans (bound.lower eq s id b c)

theorem Pack.sub (h : Pack R p k) (a : ∀ x, p x → q x) : Pack R q k := by
  obtain ⟨s,b,c,e⟩ := h
  exact ⟨s,b,fun x hx => a x (c x hx),e⟩

theorem Pack.add (h : Pack R p k) (g : Pack R q l) (eq : Equivalence R)
    (sep : ∀ x y, p x → q y → ¬ R x y) : Pack R (fun x => p x ∨ q x) (k+l) := by
  obtain ⟨s,a,b,c⟩ := h
  obtain ⟨t,e,f,u⟩ := g
  have dis : Disjoint s t :=
    disjoint_left.mpr fun x hs ht => sep x x (b x hs) (f x ht) (eq.refl _)
  refine ⟨s ∪ t,by rw [card_union_of_disjoint dis]; exact Nat.add_le_add a e,
    fun x hx => (mem_union.mp hx).imp (b x) (f x),?_⟩
  intro x hx y hy r
  rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with d|d
  · exact c x a y d r
  · exact (sep _ _ (b x a) (f y d) r).elim
  · exact (sep _ _ (b y d) (f x a) (eq.symm r)).elim
  · exact u x a y d r

theorem pack_image (eq : Equivalence R) (s : Finset X) (f : X → V)
    (h : ∀ i ∈ s, p (f i)) (inj : ∀ i ∈ s, ∀ j ∈ s, R (f i) (f j) → i = j) :
    Pack R p s.card := by
  refine ⟨s.image f,?_,?_,?_⟩
  · rw [card_image_of_injOn]
    exact fun i hi j hj e => inj i hi j hj (by rw [e]; exact eq.refl _)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact h i hi
  · intro x hx y hy r
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact congrArg f (inj i hi j hj r)

theorem pack_range (eq : Equivalence R) (s : Finset X) (f : X → V)
    (inj : ∀ i ∈ s, ∀ j ∈ s, R (f i) (f j) → i = j) :
    Pack R (fun x => ∃ i ∈ s, x = f i) s.card :=
  pack_image eq s f (fun i hi => ⟨i,hi,rfl⟩) inj

theorem join_ref (h : merges R U) : Ref R U := by
  obtain ⟨a,b,_,e⟩ := h
  exact fun _ _ r => (e _ _).mpr (.inl r)

theorem join_eqv (h : merges R U) (eq : Equivalence R) : Equivalence U := by
  obtain ⟨a,b,_,e⟩ := h
  rw [rel_ext e]
  exact joined_eqv eq a b

structure Fresh (R U : Rel V) (x y : V) : Prop where
  step : merges R U
  new : U x y
  old : ¬R x y

theorem Fresh.only (h : Fresh R U x y) (g : U u v) (bad : ¬ R u v) :
    U x u := by
  obtain ⟨a,b,_,m⟩ := h.step
  have s := ((m x y).mp h.new).resolve_left h.old
  have t := ((m u v).mp g).resolve_left bad
  exact (m _ _).mpr (.inr ⟨s.1,t.1⟩)

theorem Fresh.classify (h : Fresh R U x y) (eq : Equivalence R) (u : V) (r : U x u) :
    R x u ∨ R y u := by
  obtain ⟨a,b,_,m⟩ := h.step
  have s := ((m x y).mp h.new).resolve_left h.old
  rcases (m _ _).mp r with q|⟨_,q⟩
  · exact .inl q
  have both {i j k} (a : R i k) (b : R j k) : R i j := eq.trans a (eq.symm b)
  rcases s with ⟨a|a,b|b⟩ <;> rcases q with c|c <;>
    first | exact .inl (both a c) | exact .inr (both b c) | exact (h.old (both a b)).elim

theorem Fresh.outside (h : Fresh R U x y) (ne : ¬U x u) (g : U u v) :
    R u v := by
  by_contra e
  exact ne (h.only g e)

end Lax715214Proofs.Band
