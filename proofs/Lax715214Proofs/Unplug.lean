import Lax715214Proofs.Charging

/-! Recovering the mobile play from a contraction with stationary
parts. The final partition, together with refinement, guarantees that
all those parts were untouched throughout. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W J X Y D S : Vertices} {P Q L K R M : Family}
    {k : ℕ} {g : Vertices → Vertices} {c : Seed}

theorem Parts.stationary (_p : Parts V P) (r : Parts V R) (u : Refines P Q) (v : Refines Q R)
    (a : X ∈ P) (b : X ∈ R) : X ∈ Q := by
  obtain ⟨Y,y,l⟩ := u a
  obtain ⟨Z,z,m⟩ := v y
  have eq := r.eq b z (l.trans m)
  exact (Subset.antisymm l (eq.symm ▸ m)) ▸ y

theorem Parts.remove (p : Parts (V ∪ W) P) (q : Parts W Q) (d : Disjoint V W) (u : Q ⊆ P) :
    P = restrict P V ∪ Q := by
  have aux {X} (x : X ∈ P) (n : X ∉ Q) : X ⊆ V := by
    intro v m
    rcases mem_union.mp (p.sub x m) with a|a
    · exact a
    obtain ⟨_,b,l⟩ := q.cover a
    exact (n (p.unique (u b) x l m ▸ b)).elim
  ext X
  rw [mem_union]
  constructor
  · intro x
    by_cases b : X ∈ Q
    · exact .inr b
    exact .inl (mem_restrict.mpr ⟨p.ne x,X,x,inter_eq_left.mpr (aux x b)⟩)
  rintro (a|a)
  · obtain ⟨⟨v,m⟩,Y,y,rfl⟩ := mem_restrict.mp a
    have n : Y ∉ Q := fun b => disjoint_left.mp d (mem_inter.mp m).2
      (q.sub b (mem_inter.mp m).1)
    rwa [inter_eq_left.mpr (aux y n)]
  exact u a

theorem restrict_union (p : Parts V P) (q : Parts W Q) (d : Disjoint V W) :
    restrict (P ∪ Q) V = P := by
  exact ((p.union q d).project subset_union_left).ext p fun x a => by
    rw [(p.union q d).restrict_eq subset_union_left a,(p.union q d).block_eq
      (mem_union_left Q (p.has a)) (p.mem a),inter_eq_left.mpr (p.sub (p.has a))]

namespace Wired

variable (h : Wired E S D J M R k g c)
include h

theorem unplug (z : Reach (trial E D c) (startAt D c) P) (stay : fixed R g ⊆ P) :
    Play (trial E D c) (R.image g) k (singles D ∪ M.image g) (restrict P (mobileSet D M g)) := by
  have init := h.dparts
  rw [h.split] at init
  have q := z.parts init
  have step : Walk (Legal (trial E D c) (R.image g) k)
      (restrict (startAt D c) (mobileSet D M g)) (restrict P (mobileSet D M g)) := by
    apply z.walk.map init (fun X => restrict X (mobileSet D M g))
    · exact fun p _ m _ => m.restrict p _
    intro U p u v w
    have sub : fixed R g ⊆ U := fun _ a =>
      init.stationary q u v (by rw [h.start]; exact mem_union_right _ a) (stay a)
    exact h.uncharge (p.project subset_union_left) ((p.remove h.fixedParts h.fixedDis sub) ▸ w)
  rwa [h.start,restrict_union h.mobileParts h.fixedParts h.fixedDis] at step

end Wired
end
end Lax715214Proofs
