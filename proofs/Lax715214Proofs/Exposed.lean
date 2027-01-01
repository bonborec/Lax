import Lax715214Proofs.Exit

/-! The alternatives for a shared edge. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def Plain (E : Edges) (W : Vertices) (P : Family) (X : Vertices) :=
  ∀ ⦃Z⦄, Z ∈ redSet E P X → Z ⊆ W

structure Exposed (E : Edges) (W : Vertices) (P L : Family) (X Y S : Vertices) : Prop where
  shared : Shared E P L X Y
  spare : Only E P Y X
  boundary : S ∈ redSet E P X
  outside : ¬ S ⊆ W
  inside : ∀ D ∈ L, D ⊆ Y ∪ X

variable {E : Edges} {V W X Y Z U A B M D T : Vertices} {P Q L : Family}
    {H : History E V} {i : ℕ}

theorem shared_alternative (p : Parts V P) (w : Width E P) (wv : W ⊆ V) (sep : Separated W P)
    (l : L ⊆ comps E W) (k : 1 < L.card) (h : Shared E P L X Y) (s : Only E P Y X) :
    (∃ S, Exposed E W P L X Y S) ∨
    (Plain E W P X ∧ ∃ D ∈ L, D ⊆ Y ∪ X) ∨
    ∃ D ∈ L, ∃ T ∈ L, D ≠ T ∧ ∃ Z, Triad E W P D T Y X Z := by
  have bx := h.broad sep l k
  have by' := h.symm.broad sep l k
  have ry := h.red sep l k
  by_cases a : Plain E W P X
  · right
    by_cases b : ∃ D ∈ L, D ⊆ Y ∪ X
    · exact .inl ⟨a,b⟩
    push Not at b
    have arm (D) (d : D ∈ L) := escape_arm p wv sep (l d) h.2.1 h.1 h.2.2.1.symm
      by' bx s (h.symm.2.2.2 D d).left (b D d)
    obtain ⟨D,d,T,t,n⟩ := one_lt_card.mp k
    obtain ⟨Z,z,zy,_,f⟩ := arm D d
    obtain ⟨U,u,uy,_,g⟩ := arm T t
    obtain rfl := (w.two h.1 ry z zy.symm u).resolve_left uy
    obtain ⟨m,e,_⟩ := mem_redSet.mp z
    exact .inr ⟨D,d,T,t,n,_,Triad.make sep (l d) (l t) n h.2.1 h.1 m h.2.2.1.symm e zy.symm f g⟩
  unfold Plain at a
  push Not at a
  obtain ⟨S,u,ns⟩ := a
  have ys : Y ≠ S := fun e => ns (e ▸ by'.1)
  refine .inl ⟨S,h,s,u,ns,?_⟩
  intro D d
  by_contra v
  obtain ⟨Z,z,zy,zw,_⟩ := escape_arm p wv sep (l d) h.2.1 h.1 h.2.2.1.symm
    by' bx s (h.symm.2.2.2 D d).left v
  exact ns (((w.two h.1 ry u ys z).resolve_left zy) ▸ zw)

theorem expose (H : History E V) (wv : W ⊆ V) (sep : Separated W (H.part i))
    (l : L ⊆ comps E W) (k : 1 < L.card) (h : Shared E (H.part i) L X Y) :
    ∃ j ≤ i, (∃ A B S, Exposed E W (H.part j) L A B S) ∨
      (∃ A B, Shared E (H.part j) L A B ∧ Only E (H.part j) B A ∧
        Plain E W (H.part j) A ∧ ∃ D ∈ L, D ⊆ B ∪ A) ∨
      ∃ D ∈ L, ∃ T ∈ L, D ≠ T ∧ ∃ A M B, Triad E W (H.part j) D T A M B ∧
        Only E (H.part j) A M ∧ Only E (H.part j) B M := by
  obtain ⟨r,ri,A,B,u,s⟩ := shared_spare H sep l k h
  have a := sep.earlier (H.refines ri)
  rcases shared_alternative (H.parts r) (H.width r) wv a l k u s with
    ⟨S,v⟩|v|⟨D,d,T,t,n,Z,g⟩
  · exact ⟨r,ri,.inl ⟨A,B,S,v⟩⟩
  · exact ⟨r,ri,.inr (.inl ⟨A,B,u,s,v⟩)⟩
  obtain ⟨j,m,e⟩ := three_parts H wv a (l d) (l t) n ⟨_,_,_,g⟩
  exact ⟨j,m.trans ri,.inr (.inr ⟨D,d,T,t,n,e⟩)⟩

end
end Lax715214Proofs
