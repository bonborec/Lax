import Lax715214Proofs.Three

/-! A connected branch meeting a family of broad parts with no red
edges leaving it in the interior is contained in the family. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B M D T : Vertices} {P Q L : Family}

def Enclosed (E : Edges) (W : Vertices) (P L : Family) :=
  ∀ ⦃X⦄, X ∈ L → X ∈ P ∧ Broad E W X ∧
    ∀ ⦃Y⦄, Y ∈ redSet E P X → Y ⊆ W → Y ∈ L

theorem Enclosed.contains (h : Enclosed E W P L) (p : Parts V P) (wv : W ⊆ V)
    (sep : Separated W P) (d : D ∈ comps E W) (x : X ∈ L) (m : (D ∩ X).Nonempty) :
    D ⊆ flat L := by
  obtain ⟨v,hv⟩ := m
  have sub := (comps_parts _ _).sub d
  apply (comp_conn d).closed (mem_inter.mp hv).1 (mem_flat.mpr ⟨_,x,(mem_inter.mp hv).2⟩)
  intro u _ z l e a
  obtain ⟨A,b,t⟩ := mem_flat.mp a
  obtain ⟨B,k,s⟩ := p.cover (wv (sub l))
  obtain ⟨_,br,f⟩ := h b
  have bw := sep k s (sub l)
  refine mem_flat.mpr ⟨B,?_,s⟩
  by_cases eq : B = A
  · exact eq.symm ▸ b
  exact f (mem_redSet.mpr ⟨k,eq,br.red bw ⟨_,t,_,s,e⟩⟩) bw

theorem Triad.isolated (h : Triad E W P D T X M Y) (w : Width E P)
    (x : Only E P X M) (y : Only E P Y M) :
    ∀ ⦃Z⦄, Z ∈ ({X,M,Y} : Family) → Z ∈ P ∧ Broad E W Z ∧
      ∀ ⦃A⦄, A ∈ redSet E P Z → A ∈ ({X,M,Y} : Family) := by
  intro Z z
  simp only [mem_insert,mem_singleton] at z ⊢
  rcases z with rfl|rfl|rfl
  · exact ⟨h.left,h.bx,fun _ a => .inr (.inl (x a))⟩
  · exact ⟨h.mid,h.bm,fun _ a => (h.closed w a).imp_right Or.inr⟩
  exact ⟨h.right,h.by',fun _ a => .inr (.inl (y a))⟩

theorem Triad.enclosed (h : Triad E W P D T X M Y) (w : Width E P)
    (x : Only E P X M) (y : Only E P Y M) :
    Enclosed E W P {X,M,Y} := by
  intro Z z
  obtain ⟨a,b,c⟩ := h.isolated w x y z
  exact ⟨a,b,fun _ r _ => c r⟩

theorem Triad.contains (h : Triad E W P D T X M Y) (p : Parts V P) (w : Width E P)
    (wv : W ⊆ V) (sep : Separated W P) (x : Only E P X M) (y : Only E P Y M)
    (d : D ∈ comps E W) (t : T ∈ comps E W) :
    D ⊆ X ∪ (M ∪ Y) ∧ T ⊆ X ∪ (M ∪ Y) := by
  have u := h.enclosed w x y
  have v : flat {X,M,Y} = X ∪ (M ∪ Y) := by simp [flat]
  rw [← v]
  exact ⟨u.contains p wv sep d (mem_insert_self _ _) h.first.edge.left,
    u.contains p wv sep t (mem_insert_self _ _) h.second.edge.left⟩

end
end Lax715214Proofs
