import Lax715214Proofs.Exposed

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def partials (L : Family) (X : Vertices) : Family :=
  (near L X).filter fun D => ¬ D ⊆ X

def edgeFamily (E : Edges) (L : Family) (X Y : Vertices) :=
  L.filter fun D => Across E D X Y

variable {E : Edges} {V W X Y Z U A B M D T : Vertices} {P Q L : Family} {k : ℕ}

theorem mem_partials : D ∈ partials L X ↔ D ∈ L ∧ (D ∩ X).Nonempty ∧ ¬ D ⊆ X := by
  simp [partials,and_assoc]

theorem many_shared (p : Parts V P) (w : Width E P) (wv : W ⊆ V) (sep : Separated W P)
    (l : L ⊆ comps E W) (x : X ∈ P) (pos : 1 ≤ k)
    (many : 2*k ≤ (partials L X).card) :
    ∃ Y, Shared E P (edgeFamily E L X Y) X Y ∧ k ≤ (edgeFamily E L X Y).card := by
  obtain ⟨D,d,T,t,n⟩ := one_lt_card.mp (show 1 < (partials L X).card by omega)
  obtain ⟨a,m,_⟩ := mem_partials.mp d
  obtain ⟨b,r,_⟩ := mem_partials.mp t
  obtain ⟨v,hv⟩ := m
  have xw := sep x (mem_inter.mp hv).2 ((comps_parts _ _).sub (l a) (mem_inter.mp hv).1)
  have br := broad_of_two (l a) (l b) n xw (mem_partials.mp d).2.1 r
  let R := redSet E P X
  have cover : partials L X ⊆ R.biUnion (edgeFamily E L X) := by
    intro C c
    obtain ⟨g,f,o⟩ := mem_partials.mp c
    obtain ⟨i,u,j,s,e⟩ := (comp_conn (l g)).exit f o
    have jw := (comps_parts _ _).sub (l g) (mem_inter.mp s).1
    obtain ⟨Y,y,hj⟩ := p.cover (wv jw)
    have ne : Y ≠ X := fun k => (mem_sdiff.mp (mem_inter.mp s).2).2 (k ▸ hj)
    have edge : Across E C X Y := ⟨i,u,j,mem_inter.mpr ⟨(mem_inter.mp s).1,hj⟩,e⟩
    exact mem_biUnion.mpr ⟨Y,mem_redSet.mpr ⟨y,ne,br.red (sep y hj jw) edge.link⟩,
      mem_filter.mpr ⟨g,edge⟩⟩
  by_contra! no
  have bound : ∀ Y ∈ R, (edgeFamily E L X Y).card ≤ k-1 := by
    intro Y y
    obtain ⟨z,ne,_⟩ := mem_redSet.mp y
    have := no Y ⟨x,z,ne.symm,fun _ e => (mem_filter.mp e).2⟩
    omega
  have le := (card_le_card cover).trans ((card_biUnion_le_card_mul R _ _ bound).trans
    (Nat.mul_le_mul_right _ (w x)))
  omega

end
end Lax715214Proofs
