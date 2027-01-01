import Lax715214Proofs.Blueprint

/-! Move an experiment to a different realization of the same
mobile roles and pin rows. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def recode (M : Family) (g : Vertices → Vertices) (X : Vertices) :=
  if X ∈ M then g X else X

variable {E F : Edges} {V J X Y Z U A B D T S : Vertices} {P Q L K R M N : Family}
    {x y k : ℕ} {g f : Vertices → Vertices} {c : Seed}

theorem Bij.union {α β : Type} [DecidableEq α] [DecidableEq β] {A B : Finset α}
    {U V : Finset β} {r : α → β} (a : Bij A U r) (b : Bij B V r) (d : Disjoint U V) :
    Bij (A ∪ B) (U ∪ V) r := by
  constructor
  · intro X x
    exact mem_union.mpr ((mem_union.mp x).imp (fun m => a.mem m) (fun m => b.mem m))
  · intro X Y x y e
    rcases mem_union.mp x with u|u <;> rcases mem_union.mp y with v|v
    · exact a.inj u v e
    · exact (disjoint_left.mp d (a.mem u) (e.symm ▸ b.mem v)).elim
    · exact (disjoint_left.mp d (a.mem v) (e ▸ b.mem u)).elim
    exact b.inj u v e
  intro Y y
  rcases mem_union.mp y with v|v
  · obtain ⟨X,x,rfl⟩ := a.onto v
    exact ⟨_,mem_union_left _ x,rfl⟩
  obtain ⟨X,x,rfl⟩ := b.onto v
  exact ⟨_,mem_union_right _ x,rfl⟩

theorem Bij.congr {α β : Type} {A : Finset α} {U : Finset β} {r s : α → β}
    (a : Bij A U r) (h : ∀ X ∈ A, s X = r X) : Bij A U s := by
  refine ⟨fun X x => by rw [h X x];exact a.mem x,?_,?_⟩
  · intro X Y x y e
    rw [h X x,h Y y] at e
    exact a.inj x y e
  intro Y y
  obtain ⟨X,x,rfl⟩ := a.onto y
  exact ⟨_,x,h _ x⟩

theorem Bij.recode (h : Bij M N g) (d : Disjoint (singles D) M) (e : Disjoint (singles D) N) :
    Bij (singles D ∪ M) (singles D ∪ N) (recode M g) :=
  ((Bij.id _).congr (s := Lax715214Proofs.recode M g)
    (fun _ x => if_neg (disjoint_left.mp d x))).union (h.congr (fun _ m => if_pos m)) e

theorem recode_data (d : Disjoint (singles D) M) (g : Vertices → Vertices) (x : X ∈ singles D) :
    recode M g X = X := if_neg (disjoint_left.mp d x)

theorem recode_role (g : Vertices → Vertices) (x : X ∈ M) : recode M g X = g X := if_pos x

structure CopyOf (E F : Edges) (D : Vertices) (M N R S : Family) (g f : Vertices → Vertices) :
    Prop where
  old : Disjoint (singles D) M
  new : Disjoint (singles D) N
  mob : Bij M N g
  pin : Bij R S f
  core : Agrees E F D
  contact : ∀ X ∈ singles D, ∀ Y ∈ M, color F X (g Y) ⊆ color E X Y
  aux : ∀ X ∈ M, ∀ Y ∈ M, X ≠ Y → color F (g X) (g Y) ⊆ color E X Y
  row : ∀ X ∈ singles D, ∀ Y ∈ R, color F X (f Y) ⊆ color E X Y
  joint : ∀ X ∈ M, ∀ Y ∈ R, color F (g X) (f Y) ⊆ color E X Y

theorem CopyOf.compare {S : Family} (h : CopyOf E F D M N R S g f) :
    Compares E F (singles D ∪ M) (singles D ∪ N) R S (recode M g) f := by
  refine ⟨⟨h.mob.recode h.old h.new,?_⟩,h.pin,?_⟩
  · intro X x Y y n
    rcases mem_union.mp x with a|a <;> rcases mem_union.mp y with b|b
    · rw [recode_data h.old g a,recode_data h.old g b,
        h.core.colors ((singles_parts _).sub a) ((singles_parts _).sub b)]
    · rw [recode_data h.old g a,recode_role g b]
      exact h.contact _ a _ b
    · rw [recode_role g a,recode_data h.old g b,color_comm,color_comm E X Y]
      exact h.contact _ b _ a
    rw [recode_role g a,recode_role g b]
    exact h.aux _ a _ b n
  intro X x Y y
  rcases mem_union.mp x with a|a
  · rw [recode_data h.old g a]
    exact h.row _ a _ y
  rw [recode_role g a]
  exact h.joint _ a _ y

end
end Lax715214Proofs
