import Lax715214Proofs.Isolation

/-! Contracting a module before running the projected continuation. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y A B S J D T : Vertices} {P Q : Family} {x : ℕ}

def Modular (E : Edges) (V X : Vertices) : Prop :=
  ∀ y ∈ V \ X, ¬ Red E X {y}

theorem nonred_color (h : ¬ Red E X Y) {y : ℕ} (u : x ∈ X) (v : y ∈ Y) :
    color E X Y = {ink E x y} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr (ink_mem E u v))
  intro i m
  obtain ⟨a,p,b,q,rfl⟩ := mem_color.mp m
  exact mem_singleton.mpr (uniform h p q u v)

theorem Modular.accept (h : Modular E V X) (l : X ⊆ V) (m : x ∈ X)
    (a : Accept E X) (r : Accept E (insert x (V \ X))) : Accept E V := by
  let W := V \ X
  have xw : x ∉ W := fun z => (mem_sdiff.mp z).2 m
  have d : Disjoint X W := disjoint_sdiff_self_right
  have e : X ∪ W = V := union_sdiff_of_subset l
  have init := wait_singles (a.collect ⟨x,m⟩) d (by
    intro Y y w hw
    rw [mem_singleton.mp y]
    exact h _ hw)
  rw [e] at init
  have q := init.parts (singles_parts _)
  let b := fun U : Vertices => if x ∈ U then X else U
  have first : b {x} = X := if_pos (mem_singleton_self _)
  have rest (y) (u : y ∈ W) : b {y} = {y} :=
    by unfold b; rw [if_neg (show x ∉ ({y} : Vertices) from fun k => xw ((mem_singleton.mp k).symm ▸ u))]
  have p := singles_parts (insert x W)
  have bij : Bij (singles (insert x W)) ({X} ∪ singles W) b := by
    constructor
    · intro A t
      obtain ⟨y,u,rfl⟩ := mem_image.mp t
      rcases mem_insert.mp u with rfl|u
      · simp [first]
      rw [rest y u]
      exact mem_union_right _ (mem_image_of_mem _ u)
    · intro A B t z eq
      obtain ⟨y,u,rfl⟩ := mem_image.mp t
      obtain ⟨w,v,rfl⟩ := mem_image.mp z
      rcases mem_insert.mp u with ux|uy <;> rcases mem_insert.mp v with vx|vw <;> try subst y
      all_goals try subst w
      · rfl
      · rw [first,rest _ vw] at eq
        exact (xw (mem_singleton.mp (eq ▸ m : x ∈ {w}) |>.symm ▸ vw)).elim
      · rw [first,rest _ uy] at eq
        exact (xw (mem_singleton.mp (eq.symm ▸ m : x ∈ {y}) |>.symm ▸ uy)).elim
      rwa [rest _ uy,rest _ vw] at eq
    intro A t
    rcases mem_union.mp t with t|t
    · rw [mem_singleton.mp t]
      exact ⟨_,mem_image_of_mem _ (mem_insert_self x W),first⟩
    obtain ⟨y,u,rfl⟩ := mem_image.mp t
    exact ⟨_,mem_image_of_mem _ (mem_insert_of_mem u),rest _ u⟩
  have sim : Simulates E E (singles (insert x W)) ({X} ∪ singles W) b := by
    refine ⟨bij,?_⟩
    intro A t B z ne
    obtain ⟨y,u,rfl⟩ := mem_image.mp t
    obtain ⟨w,v,rfl⟩ := mem_image.mp z
    rcases mem_insert.mp u with ux|uy <;> rcases mem_insert.mp v with vx|vw <;> try subst y
    all_goals try subst w
    · exact (ne rfl).elim
    · rw [first,rest _ vw,nonred_color (h w vw) m (mem_singleton_self _),color_singletons]
    · rw [first,rest _ uy,color_comm E _ X,nonred_color (h y uy) m (mem_singleton_self _),
        color_comm E {y} {x},color_singletons]
    rw [rest _ uy,rest _ vw]
  obtain ⟨R,k,s⟩ := sim.finish p q r
  exact ⟨_,init.trans k,s⟩

end
end Lax715214Proofs
