import Lax715214Proofs.PairSite

/-! A part meeting many branches must collect many of them whole.
Choose a smaller ancestor and avoid its distance-two red neighborhood
when selecting donors. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def whole (L : Family) (X : Vertices) :=
  L.filter fun D => D ⊆ X

def bufferZone (E : Edges) (P : Family) (X : Vertices) :=
  insert X ((redSet E P X).biUnion (redSet E P))

variable {E : Edges} {V W X Y Z U A B M D T S : Vertices} {P Q L K : Family}
    {H : History E V} {i j : ℕ}

theorem mem_whole : D ∈ whole L X ↔ D ∈ L ∧ D ⊆ X := mem_filter

theorem whole_le (L : Family) (X : Vertices) :
    (near L X).card ≤ (whole L X).card + (partials L X).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro D h
  by_cases a : D ⊆ X
  · exact mem_union_left _ (mem_whole.mpr ⟨(mem_near.mp h).1,a⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨h,a⟩)

theorem whole_near (l : L ⊆ comps E W) (X : Vertices) :
    near (whole L X) X = whole L X := by
  refine Subset.antisymm (near_subset _ _) fun D d => mem_near.mpr ⟨d,?_⟩
  obtain ⟨a,b⟩ := mem_whole.mp d
  rw [inter_eq_left.mpr b]
  exact (comp_conn (l a)).1

theorem partials_mono (h : K ⊆ L) (X : Vertices) : partials K X ⊆ partials L X :=
  fun _ m => mem_partials.mpr ⟨h (mem_partials.mp m).1,(mem_partials.mp m).2⟩

theorem bufferZone_sub (E : Edges) (x : X ∈ P) : bufferZone E P X ⊆ P := by
  apply insert_subset x
  intro Z z
  obtain ⟨Y,_,k⟩ := mem_biUnion.mp z
  exact (mem_redSet.mp k).1

theorem bufferZone_le (w : Width E P) (x : X ∈ P) : (bufferZone E P X).card ≤ 5 := by
  apply (card_insert_le _ _).trans
  have b := (card_biUnion_le_card_mul (redSet E P X) (redSet E P) 2
    (fun Y y => w (mem_redSet.mp y).1)).trans (Nat.mul_le_mul_right _ (w x))
  exact Nat.add_le_add_right b 1

structure Gathering (H : History E V) (L : Family) (i j : ℕ)
    (A X C : Vertices) (F : Family) : Prop where
  le : i ≤ j
  start : A ∈ H.part i
  stop : X ∈ H.part j
  sub : A ⊆ X
  early : C ∈ L
  held : C ⊆ A
  donors : F ⊆ L
  size : 200000 ≤ F.card
  inside : ∀ D ∈ F, D ⊆ X
  avoids : ∀ D ∈ F, ∀ B ∈ bufferZone E (H.part i) A, Disjoint D B

theorem gather_whole (H : History E V) (l : L ⊆ comps E W)
    (x : X ∈ H.part j) (mass : 250000 ≤ (near L X).card)
    (few : ∀ i ≤ j, ∀ A ∈ H.part i, (partials L A).card < 1000) :
    ∃ i A C F, Gathering H L i j A X C F := by
  let K := whole L X
  have sub : K ⊆ L := filter_subset _ _
  have bound : 249000 ≤ K.card := by
    have := whole_le L X
    have := few j le_rfl X x
    unfold K
    omega
  have high : 2000 ≤ (near K X).card := by
    rw [whole_near l X]
    exact le_trans (by decide : 2000 ≤ 249000) bound
  obtain ⟨i,u,⟨A,a,b⟩,small⟩ := first_mass H (sub.trans l) (by decide : 1 < 2000) x high
  have less := (card_le_card (partials_mono sub A)).trans_lt (few i u A a)
  have size := whole_le K A
  obtain ⟨C,c⟩ := card_pos.mp (show 0 < (whole K A).card by omega)
  obtain ⟨m,n⟩ := mem_whole.mp c
  obtain ⟨y,hy⟩ := (comp_conn (l (sub m))).1
  have ax := (H.refines u).to (H.parts j) a x (n hy) ((mem_whole.mp m).2 hy)
  let R := bufferZone E (H.part i) A
  let G := R.biUnion (near K)
  have g : G.card ≤ 5*3998 :=
    (card_biUnion_le_card_mul R (near K) 3998
      (fun Z z => small i le_rfl Z (bufferZone_sub E a z))).trans
      (Nat.mul_le_mul_right _ (bufferZone_le (H.width i) a))
  refine ⟨i,A,C,K \ G,u,a,x,ax,sub m,n,sdiff_subset.trans sub,?_,?_,?_⟩
  · have := le_card_sdiff G K
    omega
  · exact fun _ d => (mem_whole.mp (mem_sdiff.mp d).1).2
  intro D d B z
  obtain ⟨v,h⟩ := mem_sdiff.mp d
  exact disjoint_left.mpr fun w r t =>
    h (mem_biUnion.mpr ⟨B,z,mem_near.mpr ⟨v,w,mem_inter.mpr ⟨r,t⟩⟩⟩)

end
end Lax715214Proofs
