import Lax715214Proofs.Experiment

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def leads (R : Family) (a b : Vertices → ℕ) :=
  R.biUnion fun X => duo a b X ×ˢ X

def blueprint (E : Edges) (J : Vertices) (M R : Family) (k : ℕ) (a b : Vertices → ℕ) : Seed :=
  let L := roles M R
  let G := L.image (duo a b)
  (flat G,G,wiring L J a b (scheme E R k),leads R a b)

structure Wired (E : Edges) (S D J : Vertices) (M R : Family) (k : ℕ)
    (g : Vertices → Vertices) (c : Seed) : Prop where
  exp : Experiment E S D M R k
  fresh : Disjoint D J
  mem : c ∈ seeds S J
  keys : c.2.1 = (roles M R).image g
  flat_eq : c.1 = flat c.2.1
  part : Parts c.1 c.2.1
  bij : Bij (roles M R) c.2.1 g
  init : Reach (trial E D c) (singles (D ∪ c.1)) (startAt D c)
  aux : ∀ X ∈ roles M R, ∀ Y ∈ roles M R, X ≠ Y →
    color (trial E D c) (g X) (g Y) = scheme E R k X Y
  row : ∀ x ∈ D, ∀ X ∈ roles M R, ∀ y ∈ g X,
    Adj (trial E D c) x y ↔ X ∈ R ∧ ∃ s ∈ X, Adj E x s

variable {E : Edges} {V J X Y Z U A B D T S : Vertices} {P Q L K R M : Family}
    {a b : Vertices → ℕ} {x y k : ℕ} {g : Vertices → Vertices} {c : Seed}

namespace Experiment

variable (h : Experiment E S D M R k) (t : Clones (roles M R) J a b)
include h t

theorem blueprint_mem : blueprint E J M R k a b ∈ seeds S J := by
  apply mem_seeds.mpr
  refine ⟨t.vertices (Subset.refl _),?_,filter_subset _ _,?_⟩
  · intro X u
    obtain ⟨Y,y,rfl⟩ := mem_image.mp u
    exact mem_powerset.mpr (t.sub y)
  intro z m
  obtain ⟨X,r,i⟩ := mem_biUnion.mp m
  exact mem_product.mpr ⟨t.sub (role_right _ r) (mem_product.mp i).1,
    (h.pins _ r).2.1 (mem_product.mp i).2⟩

theorem blueprint_row (dj : Disjoint D J) (u : x ∈ D) (v : X ∈ roles M R)
    (m : y ∈ duo a b X) :
    Adj (trial E D (blueprint E J M R k a b)) x y ↔ X ∈ R ∧ ∃ s ∈ X, Adj E x s := by
  rw [trial_cross dj (h.blueprint_mem t) u (t.sub v m)]
  constructor
  · rintro ⟨s,w,e⟩
    obtain ⟨Y,r,z⟩ := mem_biUnion.mp w
    obtain ⟨i,j⟩ := mem_product.mp z
    obtain rfl := t.unique v (role_right _ r) m i
    exact ⟨r,s,j,e⟩
  rintro ⟨r,s,j,e⟩
  exact ⟨s,mem_biUnion.mpr ⟨X,r,mem_product.mpr ⟨m,j⟩⟩,e⟩

theorem wire (dj : Disjoint D J) : Wired E S D J M R k (duo a b) (blueprint E J M R k a b) := by
  let c := blueprint E J M R k a b
  have hc : c ∈ seeds S J := h.blueprint_mem t
  have cj := (mem_seeds.mp hc).1
  have p : Parts c.1 c.2.1 := t.parts (Subset.refl _)
  have f : Bij (roles M R) c.2.1 (duo a b) := t.bij (Subset.refl _)
  have ag := (trial_aux (E := E) dj c).mono cj
  refine ⟨h,dj,hc,rfl,rfl,p,f,?_,?_,fun _ u _ v _ m => h.blueprint_row t dj u v m⟩
  · have z : Reach (trial E D c) (singles c.1) c.2.1 :=
      ag.reach (singles_parts _) (h.pattern.prepare t)
    have clear : Clear (trial E D c) c.2.1 (singles D) := by
      intro A u B v m
      obtain ⟨X,l,rfl⟩ := f.onto u
      obtain ⟨d,r,rfl⟩ := mem_image.mp v
      obtain ⟨⟨x,i,j,s,n⟩,⟨y,g,o,w,e⟩⟩ := red_iff.mp m
      rw [mem_singleton.mp s] at n
      rw [mem_singleton.mp w] at e
      exact n (((h.blueprint_row t dj r l i).mpr ((h.blueprint_row t dj r l g).mp e.symm)).symm)
    have k' := z.wait (singles_parts _) (singles_parts _) (dj.mono_right cj).symm
      (width_singles _ _) clear
    rw [union_comm,union_comm c.2.1,← singles_union] at k'
    exact k'
  intro X u Y v n
  exact (ag.colors (p.sub (f.mem u)) (p.sub (f.mem v))).symm.trans (h.pattern.colors t u v n)

end Experiment
end
end Lax715214Proofs
