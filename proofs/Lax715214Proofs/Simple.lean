import Lax715214Proofs.Star

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B M D T S : Vertices} {P Q L K : Family}

theorem near_flat_sub (p : Parts V P) (l : K ⊆ P) (h : D ⊆ flat K) : near P D ⊆ K := by
  intro X a
  obtain ⟨x,v,m⟩ := mem_near.mp a
  obtain ⟨Y,y,k⟩ := mem_flat.mp (h (mem_inter.mp m).2)
  exact p.unique (l y) x k (mem_inter.mp m).1 ▸ y

theorem pair_star (p : Parts V P) (a : A ∈ P) (b : B ∈ P) (x : Broad E W A)
    (y : Broad E W B) (o : Only E P B A) (h : Plain E W P A)
    (d : D ⊆ B ∪ A) : Star E W P D A := by
  have sub : near P D ⊆ {B,A} := near_flat_sub p
    (insert_subset b (singleton_subset_iff.mpr a)) (by simpa [flat] using d)
  constructor
  · exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  · intro X u
    rcases mem_insert.mp (sub u) with rfl|e
    · exact y
    rwa [mem_singleton.mp e]
  · intro X u
    rcases mem_insert.mp (sub u) with rfl|e
    · exact fun _ v => (o v).symm ▸ x.1
    rwa [mem_singleton.mp e]
  intro X u n
  rwa [(mem_insert.mp (sub u)).resolve_right (fun k => n (mem_singleton.mp k))]

theorem Triad.star (h : Triad E W P D T X M Y) (p : Parts V P) (w : Width E P)
    (wv : W ⊆ V) (sep : Separated W P) (x : Only E P X M) (y : Only E P Y M)
    (d : D ∈ comps E W) (t : T ∈ comps E W) : Star E W P D M := by
  have k := h.isolated w x y
  have sub : near P D ⊆ {X,M,Y} := near_flat_sub p (fun _ z => (k z).1)
    (by simpa [flat] using (h.contains p w wv sep x y d t).1)
  refine ⟨(card_le_card sub).trans ?_,fun _ a => (k (sub a)).2.1,?_,?_⟩
  · apply (card_insert_le _ _).trans
    have := card_insert_le M ({Y} : Family)
    rw [card_singleton] at this
    omega
  · exact fun _ u _ v => (k ((k (sub u)).2.2 v)).2.1.1
  intro Z z ne
  rcases mem_insert.mp (sub z) with rfl|z
  · exact x
  rwa [mem_singleton.mp ((mem_insert.mp z).resolve_left ne)]

theorem simple_insertion : SimpleInsertion := by
  intro E V S T J bags L H j s a
  rcases a with ⟨A,B,x,y,_,u,v,o,h,D,d,_,b⟩|⟨D,d,R,r,_,X,M,Y,h,x,y⟩
  · exact s.star d (pair_star (H.parts j) x y u v o h b)
  exact s.star d (h.star (H.parts j) (H.width j) sdiff_subset (s.calm.separated (H.parts j))
    x y (s.members d) (s.members r))

end
end Lax715214Proofs
