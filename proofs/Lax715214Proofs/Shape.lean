import Lax715214Proofs.Crossings
import Lax715214Proofs.Numbering

namespace Lax715214Proofs
open Finset Classical Lax228581.TwinWidth Lax528502Proofs.AuxiliaryParts
noncomputable section

/-- The properties of an auxiliary cut that the algorithm uses.
Before the specified time the marks cover mixed blocks and both
ends of every red edge between opposite pure blocks. Afterwards
there are at most twelve pieces. -/
structure Early {E : Edges} {V : Vertices} (H : History E V) (X M : Vertices) (i : ℕ) : Prop where
  size : M.card ≤ 432
  late : (restrict (H.part i) X).card ≤ 12
  mixed : ∀ j ≤ i, ∀ T ∈ H.part j, (T ∩ X).Nonempty → ¬T ⊆ X →
    (T ∩ M).Nonempty ∧ (redSet E (H.part j) T).card = 2
  cross : ∀ j ≤ i, ∀ T ∈ H.part j, T ⊆ X → ∀ U ∈ H.part j, Disjoint U X → Red E T U →
    (T ∩ M).Nonempty ∧ (U ∩ M).Nonempty

def Shape {E : Edges} {V : Vertices} (H : History E V) (X : Vertices) :=
  X ⊆ V ∧ ∃ M i, Early H X M i

variable {α : Type} {E : Edges} {e : α ↪ ℕ} {P : Finset (Finset α)}
    {A B : Finset α} {G : SimpleGraph α}

theorem Aux.Mark.map (h : Aux.Mark A B) (e : α ↪ ℕ) : (B.map e ∩ A.map e).Nonempty := by
  obtain ⟨x,hx,ax⟩ := h
  exact ⟨_,mem_inter.mpr ⟨mem_map_of_mem e hx,mem_map_of_mem e ax⟩⟩

theorem map_subset_univ [Fintype α] (e : α ↪ ℕ) (X : Finset α) : X.map e ⊆ univ.map e :=
  map_subset_map.mpr (subset_univ _)

variable [Fintype α] [DecidableEq α] {S : PartitionSequence G 2}
    {H : History E (univ.map e)} {i : ℕ}

theorem few_at (hi : i ≤ S.stepCount) (r : A ∈ S.partition i) (e : α ↪ ℕ) :
    (restrict (number e (S.partition i)) ((region S i A).map e)).card ≤ 12 := by
  let X := (region S i A).map e
  have sub : restrict (number e (S.partition i)) X ⊆
      (Aux.vicinity S i A).image (fun T => T.map e ∩ X) := by
    intro T ht
    obtain ⟨⟨x,hx⟩,U,hU,rfl⟩ := mem_restrict.mp ht
    obtain ⟨D,d,rfl⟩ := mem_number.mp hU
    obtain ⟨h,k⟩ := mem_inter.mp hx
    obtain ⟨x,hxm,rfl⟩ := mem_map.mp h
    exact mem_image.mpr ⟨D,Aux.vicinity_mem hi d hxm ((mem_map' e).mp k),rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (Aux.vicinity_card hi r))

theorem Numbers.shape (h : Numbers E G e) (hs : ∀ i, number e (S.partition i) = H.part i)
    (hi : i ≤ S.stepCount) (ha : A ∈ Lax528502.Fringes.auxiliary G S i) :
    Shape H (A.map e) := by
  obtain ⟨_,R,r,rfl⟩ := mem_aux.mp ha
  obtain ⟨M,card,ok⟩ := Aux.ready hi r
  refine ⟨map_subset_univ _ _,M.map e,i,by rw [card_map]; exact card,?_,?_,?_⟩
  · rw [← hs]; exact few_at hi r _
  · intro j ji
    rw [← hs]
    intro T t hx nx
    obtain ⟨T,ht,rfl⟩ := mem_number.mp t
    obtain ⟨x,hx⟩ := hx
    obtain ⟨xt,xr⟩ := mem_inter.mp hx
    obtain ⟨x,xtm,rfl⟩ := mem_map.mp xt
    obtain ⟨y,yt,yr⟩ := not_subset.mp nx
    obtain ⟨y,ytm,rfl⟩ := mem_map.mp yt
    have d := fun k : x ∈ region S i R ↔ y ∈ region S i R =>
      yr (mem_map_of_mem e (k.mp ((mem_map' e).mp xr)))
    obtain ⟨m,s⟩ := Aux.mixed hi ok ji ht xtm ytm d
    exact ⟨m.map _,(h.count _ _).trans s⟩
  · intro j ji
    rw [← hs]
    intro T t sub U u dis red
    obtain ⟨T,ht,rfl⟩ := mem_number.mp t
    obtain ⟨U,hu,rfl⟩ := mem_number.mp u
    have l := map_subset_map.mp sub
    have n {y} (hy : y ∈ U) (yr : y ∈ region S i R) :=
      disjoint_left.mp dis (mem_map_of_mem e hy) (mem_map_of_mem e yr)
    have ne : T ≠ U := by
      rintro rfl
      obtain ⟨x,hx⟩ := (Lax528502Proofs.PartitionStages.stages S (ji.trans hi)).nonempty _ ht
      exact n hx (l hx)
    have r : Lax528502.Fringes.Red G (S.partition j) T U :=
      ⟨ht,hu,ne,(h.red T U).mp red⟩
    obtain ⟨a,b⟩ := Aux.crossing hi ok ji r (fun x hx y hy k => n hy (k.mp (l hx)))
    exact ⟨a.map _,b.map _⟩

end
end Lax715214Proofs
