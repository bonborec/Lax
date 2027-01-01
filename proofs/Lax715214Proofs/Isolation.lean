import Lax715214Proofs.Waiting
import Lax715214Proofs.Replacement

/-! The experiment without pins or buffers. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E F : Edges} {V W X Y A B S J D T : Vertices} {P Q R bags : Family}

theorem Agrees.width (a : Agrees E F V) (p : Parts V P) (w : Width E P) : Width F P :=
  Simulates.width (b := id) ⟨Bij.id _,fun _ x _ y _ =>
    (a.colors (p.sub x) (p.sub y)).symm.subset⟩ w

theorem Agrees.reach (a : Agrees E F V) (p : Parts V P) (z : Reach E P Q) : Reach F P Q := by
  induction z with
  | start w => exact .start (a.width p w)
  | snoc z j w ih => exact ih.snoc j (a.width ((z.parts p).join j) w)

theorem Parts.one (p : Parts V P) (v : V.Nonempty) (l : P.card ≤ 1) : P = {V} := by
  obtain ⟨X,x⟩ := p.nonempty v
  have eq : P = {X} := eq_of_subset_of_card_le
    (fun Y y => mem_singleton.mpr (card_le_one.mp l Y y X x)) (by simpa using p.nonempty v)
  have f := p.flat_eq
  rw [eq] at f
  simp [flat] at f
  rwa [← f]

theorem Accept.collect (a : Accept E V) (v : V.Nonempty) : Reach E (singles V) {V} := by
  obtain ⟨Q,z,l⟩ := a
  exact ((z.parts (singles_parts V)).one v l) ▸ z

theorem isolation (eq : profile E S J D bags = profile E S J T bags)
    (hit : Hits E D bags) (ne : D.Nonempty) (dj : Disjoint D J) (tj : Disjoint T J)
    (z : Reach E (singles D) Q) (le : Q.card ≤ 4) :
    ∃ R, Reach E (singles T) R ∧ ∃ b, Bij Q R b ∧
      (∀ X ∈ Q, ∀ s ∈ S, color E X {s} = color E (b X) {s}) ∧
      (∀ X ∈ Q, ∀ Y ∈ Q, color E X Y = color E (b X) (b Y)) := by
  let c : Seed := (∅,∅,∅,∅)
  have hc : c ∈ seeds S J := mem_seeds.mpr (by simp [c])
  have core := trial_core (E := E) dj hc
  have other := trial_core (E := E) tj hc
  have init : Reach (trial E D c) (singles (D ∪ c.1)) (startAt D c) := by
    simp only [c,startAt,union_empty]
    exact .start (width_singles _ _)
  have dst : Parts (T ∪ c.1) (startAt T c) := by simpa [startAt,c] using singles_parts T
  have path : Reach (trial E D c) (startAt D c) Q := by
    simpa [c,startAt] using core.reach (singles_parts _) z
  obtain ⟨R,k,b,m⟩ := replacement eq hit ne dj hc init dst path le
  have z' : Reach E (singles T) R := by
    apply other.symm.reach (singles_parts _)
    simpa [c,startAt] using k
  have p := z.parts (singles_parts _)
  have q := z'.parts (singles_parts _)
  refine ⟨_,z',_,m.bij,?_,?_⟩
  · intro X x s a
    simpa only [inter_eq_left.mpr (p.sub x),inter_eq_left.mpr (q.sub (m.bij.mem x))] using m.row x a
  intro X x Y y
  rw [core.colors (p.sub x) (p.sub y),other.colors (q.sub (m.bij.mem x)) (q.sub (m.bij.mem y))]
  exact m.col x y

theorem isolated_accept (eq : profile E S J D bags = profile E S J T bags)
    (hit : Hits E D bags) (ne : D.Nonempty) (dj : Disjoint D J) (tj : Disjoint T J)
    (a : Accept E D) : Accept E T := by
  obtain ⟨Q,z,l⟩ := a
  obtain ⟨R,r,b,h,_⟩ := isolation eq hit ne dj tj z (l.trans (by decide))
  exact ⟨_,r,h.card.symm.trans_le l⟩

end
end Lax715214Proofs
