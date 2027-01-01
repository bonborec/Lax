import Lax715214Proofs.Stamp

/-! A trial adds a fixed number of auxiliary vertices. Its description
specifies the auxiliary start partition, edges within the auxiliaries,
and which rows of the boundary they see on the branch. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}
variable {S D' J : Vertices} {bags : Family} {F G : Edges}
variable {n : ℕ}

def Agrees (E F : Edges) (V : Vertices) : Prop :=
  ∀ ⦃x⦄, x ∈ V → ∀ ⦃y⦄, y ∈ V → (Adj E x y ↔ Adj F x y)

namespace Agrees

theorem symm (h : Agrees E F V) : Agrees F E V := fun _ a _ b => (h a b).symm

theorem mono (h : Agrees E F V) (xv : X ⊆ V) : Agrees E F X :=
  fun _ a _ b => h (xv a) (xv b)

theorem path (h : Agrees E F V) (p : Path E V x y) : Path F V x y := by
  induction p with
  | refl => exact .refl _ _ _
  | tail _ s ih => exact ih.step s.1 s.2.1 ((h s.1 s.2.1).mp s.2.2)

theorem conn (h : Agrees E F V) (p : Conn E V) : Conn F V :=
  ⟨p.1,fun _ a _ b => h.path (p.2 _ a _ b)⟩

theorem comps_eq (h : Agrees E F V) : comps E V = comps F V := by
  unfold comps
  refine image_congr fun x hx => ?_
  ext y
  exact ⟨fun a => (h.path (component_path a)).component hx,
    fun a => (h.symm.path (component_path a)).component hx⟩

theorem few (h : Agrees E F V) (k : Few E V bags n) : Few F V bags n := by
  intro W w
  rw [← (h.mono sdiff_subset).comps_eq]
  exact k W w

theorem hit (h : Agrees E F V) (k : Hits E V bags) : Hits F V bags := by
  intro M v t
  apply k M (fun D d => ⟨(v _ d).1,(h.symm.mono (v _ d).1).conn (v _ d).2⟩)
  intro X a Y b
  obtain ⟨x,hx,y,hy,e⟩ := t X a Y b
  exact ⟨_,hx,_,hy,e.imp_right ((h ((v _ a).1 hx) ((v _ b).1 hy)).mpr)⟩

theorem ink_eq (h : Agrees E F V) (hx : x ∈ V) (hy : y ∈ V) :
    ink E x y = ink F x y := by simp [ink,h hx hy]

theorem colors (h : Agrees E F V) (xv : X ⊆ V) (yv : Y ⊆ V) :
    color E X Y = color F X Y :=
  image_congr fun _ a => h.ink_eq (xv (mem_product.mp a).1) (yv (mem_product.mp a).2)

end Agrees

abbrev Seed := Vertices × Family × Edges × Edges

def seeds (S J : Vertices) : Finset Seed :=
  J.powerset ×ˢ J.powerset.powerset ×ˢ (J ×ˢ J).powerset ×ˢ (J ×ˢ S).powerset

def induced (E : Edges) (D : Vertices) := E.filter fun p => p.1 ∈ D ∧ p.2 ∈ D

def contacts (E : Edges) (D : Vertices) (F : Edges) : Edges :=
  F.biUnion fun p => (hood E D p.2).image fun x => (p.1,x)

def trial (E : Edges) (D : Vertices) (c : Seed) : Edges :=
  induced E D ∪ c.2.2.1 ∪ contacts E D c.2.2.2

def startAt (D : Vertices) (c : Seed) := singles D ∪ c.2.1

variable {c : Seed}

theorem mem_seeds : c ∈ seeds S J ↔
    c.1 ⊆ J ∧ c.2.1 ⊆ J.powerset ∧ c.2.2.1 ⊆ J ×ˢ J ∧ c.2.2.2 ⊆ J ×ˢ S := by
  simp only [seeds,mem_product,mem_powerset]

theorem mem_contacts : (x,y) ∈ contacts E D F ↔ y ∈ D ∧ ∃ s, (x,s) ∈ F ∧ Adj E y s := by
  simp only [contacts,mem_biUnion,mem_image,hood,mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x,s⟩,m,z,⟨d,a⟩,rfl,rfl⟩
    exact ⟨d,s,m,a.symm⟩
  rintro ⟨h,s,m,e⟩
  exact ⟨(x,s),m,y,⟨h,e.symm⟩,rfl,rfl⟩

theorem trial_core (dj : Disjoint D J) (hc : c ∈ seeds S J) :
    Agrees E (trial E D c) D := by
  obtain ⟨_,_,p,r⟩ := mem_seeds.mp hc
  have none (u v) (d : u ∈ D) : (u,v) ∉ c.2.2.1 ∪ contacts E D c.2.2.2 := by
    intro m
    rcases mem_union.mp m with a|b
    · exact disjoint_left.mp dj d (mem_product.mp (p a)).1
    obtain ⟨_,s,h,_⟩ := mem_contacts.mp b
    exact disjoint_left.mp dj d (mem_product.mp (r h)).1
  intro x hx y hy
  simp only [Adj,trial,union_assoc,mem_union,induced,mem_filter,hx,hy,and_true]
  have z := none x y hx
  have w := none y x hy
  simp only [mem_union] at z w
  tauto

theorem trial_aux (dj : Disjoint D J) (c : Seed) :
    Agrees c.2.2.1 (trial E D c) J := by
  intro x hx y hy
  have a := disjoint_right.mp dj hx
  have b := disjoint_right.mp dj hy
  simp [Adj,trial,induced,mem_contacts,a,b]

theorem trial_cross (dj : Disjoint D J) (hc : c ∈ seeds S J) (dx : x ∈ D) (jy : y ∈ J) :
    Adj (trial E D c) x y ↔ ∃ s, (y,s) ∈ c.2.2.2 ∧ Adj E x s := by
  have outside := disjoint_left.mp dj dx
  have ne : x ≠ y := fun eq => outside (eq.symm ▸ jy)
  have no : y ∉ D := disjoint_right.mp dj jy
  have a : (x,y) ∉ c.2.2.1 := fun k => outside (mem_product.mp ((mem_seeds.mp hc).2.2.1 k)).1
  have b : (y,x) ∉ c.2.2.1 := fun k => outside (mem_product.mp ((mem_seeds.mp hc).2.2.1 k)).2
  rw [Adj]
  simp [trial,induced,mem_contacts,dx,ne,no,a,b]

end
end Lax715214Proofs
