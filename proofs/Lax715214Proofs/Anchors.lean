import Lax715214Proofs.Shape

/-! A choice of representatives remains fixed for the entire history.
A child can supply every requested representative at its parent.
Thinning these choices is possible because parts only grow. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def Need (E : Edges) (P : Family) (X T : Vertices) : Prop :=
  (T ∩ X).Nonempty ∧ ((restrict P X).card ≤ 12 ∨ ¬T ⊆ X ∨
    ∃ U ∈ P, Disjoint U X ∧ Red E T U)

structure Anchors {E : Edges} {V : Vertices} (H : History E V) (X A : Vertices) : Prop where
  sub : A ⊆ X
  hit : ∀ i, ∀ T ∈ H.part i, Need E (H.part i) X T → (T ∩ A).Nonempty

variable {E : Edges} {P Q : Family} {V X Y A B T U M : Vertices} {H : History E V}
    {i j : ℕ} {a x : ℕ}

theorem restrict_smaller (xy : X ⊆ Y) (P : Family) : (restrict P X).card ≤ (restrict P Y).card :=
  (restrict_restrict P xy) ▸ restrict_card_le (restrict P Y) X

theorem Need.mono (h : Need E P X T) (yx : Y ⊆ X) (hy : (T ∩ Y).Nonempty) : Need E P Y T := by
  refine ⟨hy,?_⟩
  rcases h.2 with l|n|⟨U,u,d,r⟩
  · exact .inl ((restrict_smaller yx P).trans l)
  · exact .inr (.inl fun k => n (k.trans yx))
  exact .inr (.inr ⟨_,u,d.mono_right yx,r⟩)

theorem Anchors.all (H : History E V) (X : Vertices) : Anchors H X X :=
  ⟨Subset.rfl,fun _ _ _ n => n.1⟩

theorem Anchors.union (h : Anchors H X A) (k : Anchors H Y B) :
    Anchors H (X ∪ Y) (A ∪ B) := by
  refine ⟨union_subset_union h.sub k.sub,fun i T ht need => ?_⟩
  obtain ⟨x,hx⟩ := need.1
  obtain ⟨xt,xy⟩ := mem_inter.mp hx
  rcases mem_union.mp xy with a|b
  · exact (h.hit i _ ht (need.mono subset_union_left ⟨_,mem_inter.mpr ⟨xt,a⟩⟩)).mono
      (inter_subset_inter Subset.rfl subset_union_left)
  exact (k.hit i _ ht (need.mono subset_union_right ⟨_,mem_inter.mpr ⟨xt,b⟩⟩)).mono
    (inter_subset_inter Subset.rfl subset_union_right)

theorem transversal (p : Parts V P) :
    ∃ A : Vertices, A.card ≤ P.card ∧ ∀ T ∈ P, (T ∩ A).Nonempty := by
  have pick (T : Vertices) : ∃ x : ℕ, T ∈ P → x ∈ T := by
    by_cases h : T ∈ P
    · obtain ⟨x,hx⟩ := p.ne h
      exact ⟨x,fun _ => hx⟩
    exact ⟨0,fun u => False.elim (h u)⟩
  choose f hf using pick
  exact ⟨P.image f,card_image_le,fun T h => ⟨f T,mem_inter.mpr ⟨hf T h,mem_image_of_mem f h⟩⟩⟩

theorem Shape.marks (s : Shape H X) :
    ∃ B : Vertices, B.card ≤ 444 ∧
      ∀ j, ∀ T ∈ H.part j, Need E (H.part j) X T → (T ∩ B).Nonempty := by
  obtain ⟨sub,M,i,h⟩ := s
  let small (j : ℕ) := (restrict (H.part j) X).card ≤ 12
  have sm : ∃ j, small j := ⟨i,h.late⟩
  let k := Nat.find sm
  have sk : small k := Nat.find_spec sm
  obtain ⟨A,le,meet⟩ := transversal ((H.parts k).project sub)
  refine ⟨M ∪ A,(card_union_le _ _).trans (Nat.add_le_add h.size (le.trans sk)),?_⟩
  intro j T ht need
  by_cases kj : k ≤ j
  · obtain ⟨x,hx⟩ := need.1
    obtain ⟨xt,xx⟩ := mem_inter.mp hx
    obtain ⟨U,u,xu⟩ := (H.parts k).cover (sub xx)
    have ut := (H.refines kj).to (H.parts j) u ht xu xt
    obtain ⟨y,hy⟩ := meet _ (restrict_part u ⟨_,mem_inter.mpr ⟨xu,xx⟩⟩)
    obtain ⟨uy,ay⟩ := mem_inter.mp hy
    exact ⟨y,mem_inter.mpr ⟨ut (mem_inter.mp uy).1,mem_union_right _ ay⟩⟩
  have ki : k ≤ i := Nat.find_min' sm h.late
  have ji : j ≤ i := by omega
  suffices (T ∩ M).Nonempty from this.mono (inter_subset_inter Subset.rfl subset_union_left)
  by_cases tx : T ⊆ X
  · rcases need.2 with l|n|⟨U,u,d,r⟩
    · exact False.elim (kj (Nat.find_min' sm l))
    · exact False.elim (n tx)
    exact (h.cross j ji _ ht tx U u d r).1
  exact (h.mixed j ji _ ht need.1 tx).1

theorem Anchors.thin (h : Anchors H X A) (s : Shape H X) :
    ∃ B ⊆ A, B.card ≤ 444 ∧ Anchors H X B := by
  obtain ⟨M,size,hit⟩ := s.marks
  let want (x i : ℕ) := ∃ T ∈ H.part i, x ∈ T ∧ Need E (H.part i) X T
  have chooseMark (x : ℕ) : ∃ a : ℕ, ∀ i, ∀ T ∈ H.part i, x ∈ T →
      Need E (H.part i) X T → a ∈ T ∧ a ∈ A := by
    by_cases yes : ∃ i, want x i
    · obtain ⟨U,u,xu,need⟩ := Nat.find_spec yes
      obtain ⟨a,ha⟩ := h.hit _ _ u need
      obtain ⟨au,aa⟩ := mem_inter.mp ha
      refine ⟨a,fun i T t xt k => ?_⟩
      have le := Nat.find_min' yes (show want x i from ⟨_,t,xt,k⟩)
      exact ⟨(H.refines le).to (H.parts i) u t xu xt au,aa⟩
    exact ⟨0,fun i T t xt k => False.elim (yes ⟨i,T,t,xt,k⟩)⟩
  choose f hf using chooseMark
  refine ⟨M.image f ∩ A,inter_subset_right,(card_le_card inter_subset_left).trans
    (card_image_le.trans size),inter_subset_right.trans h.sub,?_⟩
  intro i T ht need
  obtain ⟨x,hx⟩ := hit i T ht need
  obtain ⟨xt,xm⟩ := mem_inter.mp hx
  obtain ⟨ft,fa⟩ := hf x i T ht xt need
  exact ⟨_,mem_inter.mpr ⟨ft,mem_inter.mpr ⟨mem_image_of_mem f xm,fa⟩⟩⟩

end
end Lax715214Proofs
