import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Relation

namespace Lax715214Proofs

abbrev Vertices := Finset ℕ
abbrev Family := Finset Vertices
abbrev Edges := Finset (ℕ × ℕ)

open Finset

/-- A partition of V into nonempty parts. -/
structure Parts (V : Vertices) (P : Family) : Prop where
  ne : ∀ {A}, A ∈ P → A.Nonempty
  sub : ∀ {A}, A ∈ P → A ⊆ V
  cover : ∀ {x}, x ∈ V → ∃ A ∈ P, x ∈ A
  unique : ∀ {A B}, A ∈ P → B ∈ P → ∀ {v}, v ∈ A → v ∈ B → A = B

def singles (V : Vertices) : Family := V.image fun x => {x}
def block (P : Family) (v : ℕ) : Vertices := (P.filter (v ∈ ·)).biUnion id
def restrict (P : Family) (X : Vertices) : Family := (P.image (· ∩ X)).erase ∅
def merge (P : Family) (A B : Vertices) : Family :=
  insert (A ∪ B) ((P.erase A).erase B)
def Join (P Q : Family) : Prop :=
  ∃ A ∈ P, ∃ B ∈ P, A ≠ B ∧ Q = merge P A B
def Move (P Q : Family) : Prop := P = Q ∨ Join P Q
def Refines (P Q : Family) : Prop := ∀ ⦃A⦄, A ∈ P → ∃ B ∈ Q, A ⊆ B

variable {V X Y Z A B D T : Vertices} {P Q R : Family} {x y : ℕ}

theorem Parts.disj (p : Parts V P) (a : A ∈ P) (b : B ∈ P) (ne : A ≠ B) :
    Disjoint A B := disjoint_left.mpr fun _ h k => ne (p.unique a b h k)

theorem Parts.eq (p : Parts V P) (a : A ∈ P) (b : B ∈ P) (le : A ⊆ B) : A = B := by
  obtain ⟨_,h⟩ := p.ne a
  exact p.unique a b h (le h)

theorem Parts.eq_of_inter (p : Parts V P) (a : A ∈ P) (b : B ∈ P) (h : (A ∩ B).Nonempty) :
    A = B := by
  obtain ⟨x,hx⟩ := h
  exact p.unique a b (mem_inter.mp hx).1 (mem_inter.mp hx).2

theorem Parts.block_eq (p : Parts V P) (a : A ∈ P) (h : x ∈ A) : block P x = A := by
  ext y
  simp only [block,mem_biUnion,mem_filter,id_eq]
  exact ⟨fun ⟨B,⟨b,hb⟩,hy⟩ => p.unique b a hb h ▸ hy,fun hy => ⟨A,⟨a,h⟩,hy⟩⟩

theorem Parts.has (p : Parts V P) (hx : x ∈ V) : block P x ∈ P := by
  obtain ⟨A,a,h⟩ := p.cover hx
  rwa [p.block_eq a h]

theorem Parts.mem (p : Parts V P) (hx : x ∈ V) : x ∈ block P x := by
  obtain ⟨A,a,h⟩ := p.cover hx
  rwa [p.block_eq a h]

theorem Parts.ext (p : Parts V P) (q : Parts V Q)
    (e : ∀ x ∈ V, block P x = block Q x) : P = Q := by
  have aux {P Q : Family} (p : Parts V P) (q : Parts V Q)
      (e : ∀ x ∈ V, block P x = block Q x) : P ⊆ Q := by
    intro A a
    obtain ⟨x,hx⟩ := p.ne a
    rw [← p.block_eq a hx,e _ (p.sub a hx)]
    exact q.has (p.sub a hx)
  exact Subset.antisymm (aux p q e) (aux q p fun _ h => (e _ h).symm)

theorem singles_parts (V : Vertices) : Parts V (singles V) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro A a
    obtain ⟨x,_,rfl⟩ := mem_image.mp a
    exact singleton_nonempty _
  · intro A a
    obtain ⟨x,h,rfl⟩ := mem_image.mp a
    exact singleton_subset_iff.mpr h
  · exact fun {x} hx => ⟨{x},mem_image_of_mem _ hx,mem_singleton_self _⟩
  · intro A B a b v h k
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    obtain ⟨y,hy,rfl⟩ := mem_image.mp b
    simp_all

@[simp] theorem block_singles (hx : x ∈ V) : block (singles V) x = {x} :=
  (singles_parts V).block_eq (mem_image_of_mem _ hx) (mem_singleton_self _)

theorem mem_merge : T ∈ merge P A B ↔ T = A ∪ B ∨ T ∈ P ∧ T ≠ A ∧ T ≠ B := by
  simp [merge,and_comm,and_assoc,and_left_comm]

theorem merge_comm (P : Family) (A B : Vertices) : merge P A B = merge P B A := by
  ext
  rw [mem_merge,mem_merge,union_comm]
  tauto

theorem Parts.merge (p : Parts V P) (a : A ∈ P) (b : B ∈ P) : Parts V (merge P A B) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro X h
    rcases mem_merge.mp h with rfl|⟨hx,_⟩
    · exact (p.ne a).mono subset_union_left
    · exact p.ne hx
  · intro X h
    rcases mem_merge.mp h with rfl|⟨hx,_⟩
    · exact union_subset (p.sub a) (p.sub b)
    · exact p.sub hx
  · intro x hx
    obtain ⟨X,h,k⟩ := p.cover hx
    by_cases e : X = A ∨ X = B
    · exact ⟨_,mem_merge.mpr (.inl rfl),by rcases e with rfl|rfl <;> simp [k]⟩
    exact ⟨X,mem_merge.mpr (.inr ⟨h,fun f => e (.inl f),fun f => e (.inr f)⟩),k⟩
  · intro X Y h k v hx hy
    rcases mem_merge.mp h with rfl|⟨x,xa,xb⟩ <;> rcases mem_merge.mp k with rfl|⟨y,ya,yb⟩
    · rfl
    · rcases mem_union.mp hx with l|r
      · exact (ya (p.unique y a hy l)).elim
      · exact (yb (p.unique y b hy r)).elim
    · rcases mem_union.mp hy with l|r
      · exact (xa (p.unique x a hx l)).elim
      · exact (xb (p.unique x b hx r)).elim
    · exact p.unique x y hx hy

theorem Parts.join (p : Parts V P) (h : Join P Q) : Parts V Q := by
  obtain ⟨A,a,B,b,_,rfl⟩ := h
  exact p.merge a b

theorem Parts.move (p : Parts V P) (h : Move P Q) : Parts V Q := by
  rcases h with rfl|h
  · exact p
  · exact p.join h

theorem Refines.refl (P : Family) : Refines P P := fun A a => ⟨A,a,Subset.refl _⟩

theorem Refines.trans (h : Refines P Q) (k : Refines Q R) : Refines P R := by
  intro A a
  obtain ⟨B,b,e⟩ := h a
  obtain ⟨D,d,l⟩ := k b
  exact ⟨_,d,e.trans l⟩

theorem Refines.block (h : Refines P Q) (p : Parts V P) (q : Parts V Q) (xv : x ∈ V) :
    block P x ⊆ block Q x := by
  obtain ⟨A,a,le⟩ := h (p.has xv)
  rw [q.block_eq a (le (p.mem xv))]
  exact le

theorem Refines.to (h : Refines P Q) (q : Parts V Q)
    (a : A ∈ P) (b : B ∈ Q) (ha : x ∈ A) (hb : x ∈ B) : A ⊆ B := by
  obtain ⟨D,d,l⟩ := h a
  rwa [← q.unique d b (l ha) hb]

theorem refines_merge (P : Family) (A B : Vertices) : Refines P (merge P A B) := by
  intro T t
  by_cases e : T = A ∨ T = B
  · exact ⟨_,mem_merge.mpr (.inl rfl),by rcases e with rfl|rfl <;> simp⟩
  exact ⟨_,mem_merge.mpr (.inr ⟨t,fun f => e (.inl f),fun f => e (.inr f)⟩),Subset.refl _⟩

theorem Join.refines (h : Join P Q) : Refines P Q := by
  obtain ⟨A,_,B,_,_,rfl⟩ := h
  exact refines_merge _ _ _

theorem Move.refines (h : Move P Q) : Refines P Q := by
  rcases h with rfl|h
  · exact .refl _
  · exact h.refines

theorem Join.card (h : Join P Q) (p : Parts V P) : Q.card + 1 = P.card := by
  obtain ⟨A,a,B,b,ne,rfl⟩ := h
  have n : A ∪ B ∉ P := fun m => ne ((p.eq a m subset_union_left).trans
    (p.eq b m subset_union_right).symm)
  have nb : B ∈ P.erase A := mem_erase.mpr ⟨ne.symm,b⟩
  have ne' : A ∪ B ∉ (P.erase A).erase B := fun m => n (mem_of_mem_erase (mem_of_mem_erase m))
  unfold merge
  rw [card_insert_of_notMem ne',card_erase_of_mem nb,card_erase_of_mem a]
  have := card_pos.mpr (show (P.erase A).Nonempty from ⟨_,nb⟩)
  rw [card_erase_of_mem a] at this
  omega

end Lax715214Proofs
