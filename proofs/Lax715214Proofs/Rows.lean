import Lax715214Proofs.Window

/-! The boundary of a collected branch. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def varying (E : Edges) (S D : Vertices) := S.filter fun s => Red E D {s}

variable {E : Edges} {V W X Y Z U A B C D T S : Vertices} {P Q L K : Family}
    {x y : ℕ}

theorem mem_varying : x ∈ varying E S D ↔ x ∈ S ∧ Red E D {x} := mem_filter

theorem varying_sub (E : Edges) (S D : Vertices) : varying E S D ⊆ S := filter_subset _ _

theorem varying_ne (h : 1 < (supports E S D).card) : (varying E S D).Nonempty := by
  by_contra no
  apply h.not_ge
  apply card_le_one.mpr
  intro X a Y b
  obtain ⟨x,u,rfl⟩ := mem_image.mp a
  obtain ⟨y,v,rfl⟩ := mem_image.mp b
  ext s
  simp only [hood,mem_filter]
  refine and_congr_right fun k => ?_
  have non : ¬ Red E D {s} := fun r => no ⟨_,mem_varying.mpr ⟨k,r⟩⟩
  rw [← ink_one,← ink_one,uniform non u (mem_singleton_self _) v (mem_singleton_self _)]

theorem supports_colors (h : supports E S D = supports E S T) (sub : X ⊆ S) :
    color E X D = color E X T := by
  have aux {D T} (k : supports E S D = supports E S T) : color E X D ⊆ color E X T := by
    intro i m
    obtain ⟨x,a,d,b,rfl⟩ := mem_color.mp m
    obtain ⟨t,c,e⟩ := same_supports k.symm b
    exact mem_color.mpr ⟨_,a,_,c,e _ (sub a)⟩
  exact Subset.antisymm (aux h) (aux h.symm)

theorem varying_eq (h : supports E S D = supports E S T) :
    varying E S D = varying E S T := by
  ext s
  rw [mem_varying,mem_varying]
  refine and_congr_right fun m => ?_
  rw [red_comm,red_comm (A := T)]
  unfold Red
  rw [supports_colors h (singleton_subset_iff.mpr m)]

theorem Calm.change (h : Calm E S T P) (eq : supports E S D = supports E S T) :
    Calm E S D P := by
  intro X a x u s
  obtain ⟨l,r⟩ := h a u s
  refine ⟨l,?_⟩
  intro d m v
  obtain ⟨t,k,e⟩ := same_supports eq.symm m
  obtain ⟨⟨y,b,z,f,n⟩,⟨w,c,j,g,p⟩⟩ := red_iff.mp v
  rw [mem_singleton.mp f] at n
  rw [mem_singleton.mp g] at p
  apply r t k
  apply red_of_diff b (mem_singleton_self t) c (mem_singleton_self t)
  rw [e y (l b),e w (l c),ink_zero.mpr n,ink_one.mpr p]
  decide

theorem Calm.rows (h : Calm E S D P) (x' : X ∈ P) (a : x ∈ X) (s : x ∈ S) :
    color E D X = color E D {x} := by
  refine Subset.antisymm ?_ (color_mono E (Subset.refl _) (singleton_subset_iff.mpr a))
  intro i m
  obtain ⟨v,u,y,b,rfl⟩ := mem_color.mp m
  apply mem_color.mpr
  refine ⟨_,u,x,mem_singleton_self _,?_⟩
  rw [ink_comm,ink_comm E v y]
  exact uniform ((h x' a s).2 v u) a (mem_singleton_self _) b (mem_singleton_self _)

theorem Calm.varying_block (h : Calm E S D P) (x' : X ∈ P) (a : x ∈ X)
    (s : x ∈ varying E S D) : X ⊆ varying E S D := by
  obtain ⟨sx,r⟩ := mem_varying.mp s
  intro y b
  have sy := (h x' a sx).1 b
  apply mem_varying.mpr
  refine ⟨sy,?_⟩
  unfold Red at r ⊢
  rwa [← h.rows x' b sy,h.rows x' a sx]

theorem constant_one (n : nbhd E V D = S) (s : x ∈ S) (o : x ∉ varying E S D)
    (a : y ∈ D) : Adj E y x := by
  have k : ¬ Red E D {x} := fun r => o (mem_varying.mpr ⟨s,r⟩)
  obtain ⟨_,_,u,b,g⟩ := mem_nbhd.mp (n.symm ▸ s : x ∈ nbhd E V D)
  exact ink_one.mp ((uniform k a (mem_singleton_self _) b (mem_singleton_self _)).trans
    (ink_one.mpr g.symm))

end
end Lax715214Proofs
