import Lax715214Proofs.Restriction

namespace Lax715214Proofs
open Finset

/-- Either orientation of an edge may occur in the input relation. -/
def Adj (E : Edges) (u v : ℕ) := u ≠ v ∧ ((u,v) ∈ E ∨ (v,u) ∈ E)
instance {E : Edges} {u v : ℕ} : Decidable (Adj E u v) := by unfold Adj; infer_instance

def ink (E : Edges) (u v : ℕ) : ℕ := if Adj E u v then 1 else 0
def color (E : Edges) (A B : Vertices) : Finset ℕ :=
  (A ×ˢ B).image fun t => ink E t.1 t.2

def Both (c : Finset ℕ) : Prop := 0 ∈ c ∧ 1 ∈ c
instance {c : Finset ℕ} : Decidable (Both c) := by unfold Both; infer_instance

def Red (E : Edges) (A B : Vertices) := Both (color E A B)
instance {E : Edges} {A B : Vertices} : Decidable (Red E A B) := by unfold Red; infer_instance

def redSet (E : Edges) (P : Family) (A : Vertices) :=
  P.filter fun B => B ≠ A ∧ Red E A B
def Width (E : Edges) (P : Family) : Prop :=
  ∀ ⦃A⦄, A ∈ P → (redSet E P A).card ≤ 2

variable {V X Y Z A B D T : Vertices} {P Q R : Family} {x y u v i : ℕ}
    {E F : Edges}

theorem Adj.symm (h : Adj E x y) : Adj E y x := ⟨h.1.symm,h.2.symm⟩
@[simp] theorem ink_one : ink E x y = 1 ↔ Adj E x y := by simp [ink]
@[simp] theorem ink_zero : ink E x y = 0 ↔ ¬Adj E x y := by simp [ink]
theorem ink_comm (E : Edges) (x y : ℕ) : ink E x y = ink E y x := by
  by_cases h : Adj E x y
  · rw [ink_one.mpr h,ink_one.mpr h.symm]
  · rw [ink_zero.mpr h,ink_zero.mpr (mt Adj.symm h)]

theorem mem_color : i ∈ color E A B ↔ ∃ x ∈ A, ∃ y ∈ B, ink E x y = i := by
  simp [color,and_assoc]

theorem ink_mem (E : Edges) (hx : x ∈ A) (hy : y ∈ B) :
    ink E x y ∈ color E A B := mem_color.mpr ⟨x,hx,y,hy,rfl⟩

theorem color_sub (E : Edges) (A B : Vertices) : color E A B ⊆ {0,1} := by
  intro i hi
  obtain ⟨x,_,y,_,rfl⟩ := mem_color.mp hi
  unfold ink
  split <;> simp

theorem color_comm (E : Edges) (A B : Vertices) : color E A B = color E B A := by
  ext i
  simp only [mem_color]
  constructor <;> rintro ⟨x,hx,y,hy,rfl⟩ <;> exact ⟨_,hy,_,hx,ink_comm _ _ _⟩

theorem color_mono (E : Edges) (a : A ⊆ X) (b : B ⊆ Y) :
    color E A B ⊆ color E X Y := by
  intro i hi
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_color.mp hi
  exact ink_mem E (a hx) (b hy)

theorem color_union (E : Edges) (A B T : Vertices) :
    color E (A ∪ B) T = color E A T ∪ color E B T := by
  ext i
  simp only [mem_color,mem_union]
  grind

theorem color_union_right (E : Edges) (T A B : Vertices) :
    color E T (A ∪ B) = color E T A ∪ color E T B := by
  rw [color_comm,color_union,color_comm E A,color_comm E B]

@[simp] theorem color_singletons (E : Edges) (x y : ℕ) :
    color E {x} {y} = {ink E x y} := by
  ext i
  simp [mem_color,eq_comm]

theorem Red.symm (h : Red E A B) : Red E B A := by
  unfold Red
  rwa [color_comm]
theorem red_comm : Red E A B ↔ Red E B A := ⟨.symm,.symm⟩
theorem Red.mono (h : Red E A B) (a : A ⊆ X) (b : B ⊆ Y) :
    Red E X Y := ⟨color_mono E a b h.1,color_mono E a b h.2⟩

theorem Red.full (h : Red E A B) : color E A B = {0,1} := by
  apply Subset.antisymm (color_sub E _ _)
  exact insert_subset h.1 (singleton_subset_iff.mpr h.2)

theorem red_of_diff (hx : x ∈ A) (hy : y ∈ B) (hu : u ∈ A) (hv : v ∈ B)
    (diff : ink E x y ≠ ink E u v) : Red E A B := by
  have h := ink_mem E hx hy
  have k := ink_mem E hu hv
  unfold Red Both
  unfold ink at *
  split at h <;> split at k <;> simp_all

theorem uniform (h : ¬ Red E A B) (hx : x ∈ A) (hy : y ∈ B)
    (hu : u ∈ A) (hv : v ∈ B) : ink E x y = ink E u v :=
  by_contra fun e => h (red_of_diff hx hy hu hv e)

theorem red_iff : Red E A B ↔
    (∃ x ∈ A, ∃ y ∈ B, ¬ Adj E x y) ∧ (∃ x ∈ A, ∃ y ∈ B, Adj E x y) := by
  simp [Red,Both,mem_color]

@[simp] theorem mem_redSet : B ∈ redSet E P A ↔ B ∈ P ∧ B ≠ A ∧ Red E A B :=
  mem_filter

theorem redSet_sub (E : Edges) (P : Family) (A : Vertices) :
    redSet E P A ⊆ P := filter_subset _ _

theorem Width.two (w : Width E P) (a : A ∈ P)
    (h : B ∈ redSet E P A) (k : D ∈ redSet E P A) (ne : B ≠ D)
    (t : T ∈ redSet E P A) : T = B ∨ T = D := by
  by_contra! e
  exact Nat.not_lt_of_le (w a) (two_lt_card_iff.mpr ⟨_,_,_,t,h,k,e.1,e.2,ne⟩)

theorem width_small (E : Edges) (h : P.card ≤ 3) : Width E P := by
  intro A a
  have le : redSet E P A ⊆ P.erase A := by
    intro B b
    exact mem_erase.mpr ⟨(mem_redSet.mp b).2.1,(mem_redSet.mp b).1⟩
  apply (card_le_card le).trans
  rw [card_erase_of_mem a]
  omega

theorem width_singles (E : Edges) (V : Vertices) : Width E (singles V) := by
  intro A a
  obtain ⟨x,_,rfl⟩ := mem_image.mp a
  have eq : redSet E (singles V) {x} = ∅ := by
    apply eq_empty_of_forall_notMem
    intro B b
    obtain ⟨h,_,red⟩ := mem_redSet.mp b
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    simp [Red,Both] at red
    omega
  simp [eq]

theorem Width.restrict (w : Width E P) (X : Vertices) :
    Width E (restrict P X) := by
  intro T t
  obtain ⟨_,A,a,rfl⟩ := mem_restrict.mp t
  apply le_trans _ (w a)
  apply card_le_card_of_surjOn (fun B => B ∩ X)
  intro Y y
  obtain ⟨hy,ne,red⟩ := mem_redSet.mp y
  obtain ⟨_,B,b,rfl⟩ := mem_restrict.mp hy
  exact ⟨B,mem_redSet.mpr ⟨b,fun h => ne (by rw [h]),
    red.mono inter_subset_left inter_subset_left⟩,rfl⟩

end Lax715214Proofs
