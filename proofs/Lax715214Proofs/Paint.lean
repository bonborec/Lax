import Lax715214Proofs.Insertion
import Lax715214Proofs.Attach

/-! Compatibility of old parts and newly prepared pieces. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V S T J D X Y U Z : Vertices} {bags L : Family} {j : ℕ} {H : History E V}

theorem Broad.zero {x : ℕ} (h : Broad E V Y) (u : x ∈ X) (v : x ∈ V) :
    0 ∈ color E X Y := by
  obtain ⟨A,a,m⟩ := (comps_parts E V).cover v
  obtain ⟨y,k,n⟩ := not_subset.mp (h.2 _ a)
  exact mem_color.mpr ⟨_,u,_,k,ink_zero.mpr (fun e => n (comp_step a m (h.1 k) e))⟩

theorem color_across (h : ∀ t ∈ Z, color E U {t} ⊆ color E Y {t}) :
    color E Z U ⊆ color E Z Y := by
  intro i m
  obtain ⟨v,a,w,b,rfl⟩ := mem_color.mp m
  rw [ink_comm]
  rw [color_comm E Z Y]
  exact color_mono E (Subset.refl _) (singleton_subset_iff.mpr a)
    (h _ a (ink_mem E b (mem_singleton_self _)))

namespace Scene

variable (s : Scene H S T J bags L j)
include s

theorem no_link (x : X ⊆ V \ S) (y : Y ⊆ T) : ¬ Link E X Y := by
  rintro ⟨v,a,w,b,e⟩
  have vV := (mem_sdiff.mp (x a)).1
  have n := disjoint_left.mp s.apart vV
  exact (mem_sdiff.mp (x a)).2 (s.nbr ▸ mem_nbhd.mpr ⟨mem_union_left _ vV,n,_,y b,e⟩)

theorem part_cases (x : X ∈ H.part j) : X ⊆ S ∨ X ⊆ V \ S := by
  by_cases a : (X ∩ S).Nonempty
  · obtain ⟨_,v⟩ := a
    exact .inl (s.calm x (mem_inter.mp v).1 (mem_inter.mp v).2).1
  exact .inr (diff_sub ((H.parts _).sub x)
    (disjoint_left.mpr fun _ m k => a ⟨_,mem_inter.mpr ⟨m,k⟩⟩))

theorem paint (x : X ∈ H.part j) (_y : Y ∈ H.part j) (b : Broad E (V \ S) Y)
    (u : U ⊆ T) (row : ∀ t ∈ S, color E U {t} ⊆ color E Y {t}) :
    color E X U ⊆ color E X Y := by
  rcases s.part_cases x with a|a
  · exact color_across fun _ k => row _ (a k)
  intro i m
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_color.mp m
  rw [ink_zero.mpr (fun z => s.no_link a u ⟨_,hv,_,hw,z⟩)]
  exact b.zero hv (a hv)

theorem clean (x : X ∈ H.part j) (y : Y ∈ H.part j) (b : Broad E (V \ S) Y)
    (pl : Plain E (V \ S) (H.part j) Y)
    (u : U ⊆ T) (row : ∀ t ∈ S, color E U {t} ⊆ color E Y {t}) : ¬ Red E X U := by
  intro red
  rcases s.part_cases x with a|a
  · obtain ⟨v,m⟩ := (H.parts j).ne x
    have no : ¬ X ⊆ V \ S := fun k => (mem_sdiff.mp (k m)).2 (a m)
    have ne : X ≠ Y := fun e => no (e.symm ▸ b.1)
    have k := s.paint x y b u row
    exact no (pl (mem_redSet.mpr ⟨x,ne,Red.symm ⟨k red.1,k red.2⟩⟩))
  exact s.no_link a u (red_iff.mp red).2

end Scene
end
end Lax715214Proofs
