import Lax715214Proofs.Clones

namespace Lax715214Proofs
open Finset Classical
noncomputable section

abbrev Paint := Vertices → Vertices → Vertices

structure Pattern (L : Family) (q : Paint) : Prop where
  symm : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → q X Y = q Y X
  sub : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → X ≠ Y → q X Y ⊆ {0,1}
  ne : ∀ ⦃X Y⦄, X ∈ L → Y ∈ L → X ≠ Y → (q X Y).Nonempty
  degree : ∀ ⦃X⦄, X ∈ L → (L.filter fun Y => Y ≠ X ∧ Both (q X Y)).card ≤ 2

def wired (a : Vertices → ℕ) (q : Paint) (X Y : Vertices) (x y : ℕ) :=
  X ≠ Y ∧ 1 ∈ q X Y ∧ (0 ∈ q X Y → x = a X ∧ y = a Y)

def wiring (L : Family) (J : Vertices) (a b : Vertices → ℕ) (q : Paint) : Edges :=
  (J ×ˢ J).filter fun z => ∃ X ∈ L, ∃ Y ∈ L, z.1 ∈ duo a b X ∧ z.2 ∈ duo a b Y ∧
    wired a q X Y z.1 z.2

variable {E : Edges} {V J X Y Z U A B M D T : Vertices} {P Q L K R S : Family}
    {a b : Vertices → ℕ} {x y : ℕ} {q : Paint}

namespace Pattern

variable (h : Pattern L q) (c : Clones L J a b)
include h c

theorem adj (u : X ∈ L) (v : Y ∈ L) (m : x ∈ duo a b X) (n : y ∈ duo a b Y) :
    Adj (wiring L J a b q) x y ↔ wired a q X Y x y := by
  constructor
  · rintro ⟨_,r|r⟩
    · obtain ⟨_,A,f,B,g,i,j,t⟩ := mem_filter.mp r
      rwa [c.unique f u i m,c.unique g v j n] at t
    obtain ⟨_,A,f,B,g,i,j,t⟩ := mem_filter.mp r
    rw [c.unique f v i n,c.unique g u j m] at t
    unfold wired at t ⊢
    rw [h.symm u v]
    exact ⟨t.1.symm,t.2.1,fun k => (t.2.2 k).symm⟩
  intro t
  exact ⟨fun e => t.1 (c.unique u v m (e.symm ▸ n)),.inl (mem_filter.mpr
    ⟨mem_product.mpr ⟨c.sub u m,c.sub v n⟩,X,u,Y,v,m,n,t⟩)⟩

theorem colors (u : X ∈ L) (v : Y ∈ L) (ne : X ≠ Y) :
    color (wiring L J a b q) (duo a b X) (duo a b Y) = q X Y := by
  have pos : 1 ∈ color (wiring L J a b q) (duo a b X) (duo a b Y) ↔ 1 ∈ q X Y := by
    constructor
    · intro m
      obtain ⟨_,i,_,j,e⟩ := mem_color.mp m
      exact ((h.adj c u v i j).mp (ink_one.mp e)).2.1
    intro k
    exact mem_color.mpr ⟨_,duo_first _ _ X,_,duo_first _ _ Y,ink_one.mpr
      ((h.adj c u v (duo_first _ _ X) (duo_first _ _ Y)).mpr ⟨ne,k,fun _ => ⟨rfl,rfl⟩⟩)⟩
  have neg : 0 ∈ color (wiring L J a b q) (duo a b X) (duo a b Y) ↔ 0 ∈ q X Y := by
    constructor
    · intro m
      obtain ⟨_,i,_,j,e⟩ := mem_color.mp m
      by_contra n
      obtain ⟨z,k⟩ := h.ne u v ne
      have l := mem_singleton.mp ((mem_insert.mp (h.sub u v ne k)).resolve_left (fun f => n (f ▸ k)))
      exact ink_zero.mp e ((h.adj c u v i j).mpr ⟨ne,l ▸ k,fun r => (n r).elim⟩)
    intro k
    exact mem_color.mpr ⟨_,duo_last _ _ X,_,duo_last _ _ Y,ink_zero.mpr (fun z =>
      c.diff u u (((h.adj c u v (duo_last _ _ X) (duo_last _ _ Y)).mp z).2.2 k).1.symm)⟩
  ext i
  by_cases k : i ∈ ({0,1} : Vertices)
  · simp only [mem_insert,mem_singleton] at k
    rcases k with rfl|rfl
    · exact neg
    exact pos
  exact iff_of_false (fun m => k (color_sub _ _ _ m)) (fun m => k (h.sub u v ne m))

end Pattern
end
end Lax715214Proofs
