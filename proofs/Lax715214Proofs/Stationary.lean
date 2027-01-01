import Lax715214Proofs.WiredCopy

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def fixed (R : Family) (g : Vertices → Vertices) := insert (g ∅) (R.image g)
def mobileSet (D : Vertices) (M : Family) (g : Vertices → Vertices) := D ∪ flat (M.image g)

variable {E F : Edges} {V J X Y Z U A B D T S : Vertices} {P Q L K R M N : Family}
    {x y k : ℕ} {g f : Vertices → Vertices} {c : Seed}

theorem Parts.of_sub (p : Parts V P) (l : Q ⊆ P) : Parts (flat Q) Q := by
  constructor
  · intro X u; exact p.ne (l u)
  · intro X u v m; exact mem_flat.mpr ⟨_,u,m⟩
  · intro x u; exact mem_flat.mp u
  intro X Y u v x a b
  exact p.unique (l u) (l v) a b

theorem Parts.flat_disj (p : Parts V P) (l : Q ⊆ P) (r : R ⊆ P) (d : Disjoint Q R) :
    Disjoint (flat Q) (flat R) := by
  apply disjoint_left.mpr
  intro v a b
  obtain ⟨_,x,m⟩ := mem_flat.mp a
  obtain ⟨_,y,n⟩ := mem_flat.mp b
  exact disjoint_left.mp d x ((p.unique (l x) (r y) m n).symm ▸ y)

namespace Wired

variable (h : Wired E S D J M R k g c)
include h

theorem mobileSub : M.image g ⊆ c.2.1 := h.subset fun _ m => role_left _ m

theorem fixedSub : fixed R g ⊆ c.2.1 :=
  insert_subset (h.bij.mem (role_zero _ _)) (h.subset fun _ m => role_right _ m)

theorem ghost_ne : g ∅ ∉ R.image g := by
  intro m
  obtain ⟨X,x,z⟩ := mem_image.mp m
  exact (h.exp.pins _ x).1.ne_empty (h.bij.inj (role_right _ x) (role_zero _ _) z)

theorem mobileDis : Disjoint (M.image g) (fixed R g) := by
  apply disjoint_left.mpr
  intro X x y
  obtain ⟨A,u,rfl⟩ := mem_image.mp x
  rcases mem_insert.mp y with e|z
  · exact (h.exp.parts.ne u).ne_empty (h.bij.inj (role_left _ u) (role_zero _ _) e)
  obtain ⟨B,v,e⟩ := mem_image.mp z
  exact disjoint_left.mp h.exp.dis u (h.bij.inj (role_right _ v) (role_left _ u) e ▸ v)

theorem fixedParts : Parts (flat (fixed R g)) (fixed R g) := h.part.of_sub h.fixedSub

theorem fixedDis : Disjoint (mobileSet D M g) (flat (fixed R g)) :=
  disjoint_union_left.mpr ⟨h.dc.mono_right (flat_sub h.part h.fixedSub),
    h.part.flat_disj h.mobileSub h.fixedSub h.mobileDis⟩

theorem mobileParts : Parts (mobileSet D M g) (singles D ∪ M.image g) :=
  (singles_parts D).union (h.part.of_sub h.mobileSub) (h.dc.mono_right (flat_sub h.part h.mobileSub))

theorem start : startAt D c = (singles D ∪ M.image g) ∪ fixed R g := by
  unfold startAt fixed
  rw [h.keys,roles,image_insert,image_union]
  ext
  simp only [mem_union,mem_insert]
  tauto

theorem split : D ∪ c.1 = mobileSet D M g ∪ flat (fixed R g) := by
  rw [← h.dparts.flat_eq,h.start,flat_union,h.mobileParts.flat_eq]

theorem outside (u : X ∈ fixed R g) : ¬ X ⊆ mobileSet D M g := by
  obtain ⟨_,m⟩ := h.fixedParts.ne u
  exact fun l => disjoint_left.mp h.fixedDis (l m) (h.fixedParts.sub u m)

theorem ghost_clear (u : X ⊆ mobileSet D M g) : ¬ Link (trial E D c) X (g ∅) := by
  rintro ⟨x,m,y,n,e⟩
  rcases mem_union.mp (u m) with d|a
  · have r := ((h.row x d ∅ (role_zero _ _) y n).mp e).1
    exact (h.exp.pins _ r).1.ne_empty rfl
  obtain ⟨_,v,w⟩ := mem_flat.mp a
  obtain ⟨A,t,rfl⟩ := mem_image.mp v
  have l := ink_mem (trial E D c) w n
  rw [ink_one.mpr e,h.aux _ (role_left _ t) _ (role_zero _ _) (h.exp.parts.ne t).ne_empty,
    h.exp.ghost t] at l
  simp at l

theorem ghost_red (u : X ∈ R.image g) : Red (trial E D c) X (g ∅) ↔ k = 1 := by
  obtain ⟨X,x,rfl⟩ := mem_image.mp u
  unfold Red
  rw [h.aux _ (role_right _ x) _ (role_zero _ _) (h.exp.pins _ x).1.ne_empty]
  by_cases e : k = 1 <;> simp [scheme,x,e,Both]

theorem pin_clear (u : X ∈ R.image g) (v : Y ∈ R.image g) (ne : Y ≠ X) :
    ¬ Red (trial E D c) X Y := by
  obtain ⟨X,x,rfl⟩ := mem_image.mp u
  obtain ⟨Y,y,rfl⟩ := mem_image.mp v
  unfold Red
  rw [h.aux _ (role_right _ x) _ (role_right _ y) (fun e => ne (congrArg g e.symm))]
  simp [scheme,x,y,(h.exp.pins _ x).1.ne_empty,(h.exp.pins _ y).1.ne_empty,Both]

end Wired
end
end Lax715214Proofs
