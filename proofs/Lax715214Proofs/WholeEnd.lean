import Lax715214Proofs.WholePlay

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

theorem merge_extra (p : Parts V P) (d : Disjoint V T) (a : A ∈ P) (t : T.Nonempty)
    (w : Width E P) (tail : Finish E P)
    (reach : Reach E (singles (V ∪ T)) (P ∪ {T}))
    (fit : ∀ X ∈ P, color E X T ⊆ color E X A) : Accept E (V ∪ T) := by
  let f := augment (fun _ => T) {A}
  have eq {X} (n : X ≠ A) : f X = X := by simp [f,augment,n]
  have fa : f A = A ∪ T := by simp [f,augment]
  obtain ⟨v,u⟩ := t
  have ne {X} (x : X ∈ P) : X ≠ T := fun e => disjoint_left.mp d (p.sub x (e.symm ▸ u)) u
  have j : Join (P ∪ {T}) (P.image f) := by
    refine ⟨A,mem_union_left _ a,T,by simp,ne a,?_⟩
    ext X
    rw [mem_merge]
    constructor
    · intro x
      obtain ⟨Y,y,rfl⟩ := mem_image.mp x
      by_cases n : Y = A
      · exact .inl (n ▸ fa)
      rw [eq n]
      exact .inr ⟨mem_union_left _ y,n,ne y⟩
    rintro (rfl|⟨x,n,m⟩)
    · exact mem_image.mpr ⟨_,a,fa⟩
    exact mem_image.mpr ⟨_,(mem_union.mp x).resolve_right (fun k => m (mem_singleton.mp k)),eq n⟩
  have sim : Simulates E E P (P.image f) f := by
    constructor
    · apply Bij.of_inj
      intro X Y x y e
      have aux {Z} (z : Z ∈ P) (m : v ∈ f Z) : Z = A := by
        by_contra n
        rw [eq n] at m
        exact disjoint_left.mp d (p.sub z m) u
      by_cases b : X = A
      · subst X
        exact (aux y (by rw [← e,fa];exact mem_union_right _ u)).symm
      by_cases c : Y = A
      · subst Y
        exact aux x (by rw [e,fa];exact mem_union_right _ u)
      rwa [eq b,eq c] at e
    intro X x Y y n
    exact augment_fit x y n (fun Z z _ m => mem_singleton.mp m ▸ fit _ z)
      (fun _ m _ b h => (h ((mem_singleton.mp m).trans (mem_singleton.mp b).symm)).elim)
  have z := reach.snoc j (sim.width w)
  obtain ⟨_,run,k⟩ := sim.finish p (z.parts (singles_parts _)) tail
  exact ⟨_,z.trans run,k⟩

theorem Scene.whole_end (s : Scene H S T J bags L j) (c : C ∈ L)
    (a : A ∈ H.part j) (b : Broad E (V \ S) A) (l : C ⊆ A)
    (z : Play E M 1 (singles T) {T})
    (pins : ∀ X ∈ M, Only E (H.part j) X A)
    (cover : near (H.part j) (varying E S T) ⊆ M) : Accept E (V ∪ T) := by
  have run := z.restore (singles_parts _) (H.parts j) s.apart.symm (H.width j) (by
    intro X x
    have u : redSet E (H.part j) X ⊆ {A} := fun _ m => mem_singleton.mpr (pins X x m)
    have := card_le_card u
    rw [card_singleton] at this
    omega) (by
    intro X x n Y y r
    obtain rfl := mem_singleton.mp y
    rcases s.part_cases x with sub|sub
    · obtain ⟨v,u⟩ := (H.parts j).ne x
      apply n
      apply cover
      refine mem_near.mpr ⟨x,v,mem_inter.mpr ⟨u,mem_varying.mpr ⟨sub u,?_⟩⟩⟩
      unfold Red
      rw [← s.calm.rows x u (sub u)]
      exact r.symm
    exact s.no_link sub (Subset.refl _) (red_iff.mp r).2)
  rw [union_comm,union_comm ({T} : Family)] at run
  apply merge_extra (H.parts j) s.apart a (comp_conn s.comp).1 (H.width j) s.tail (s.wait.trans run)
  intro X x
  apply s.paint x a b (Subset.refl _)
  intro v m
  rw [color_comm,color_comm E A,← supports_colors (s.support c) (singleton_subset_iff.mpr m)]
  exact color_mono _ (Subset.refl _) l

end
end Lax715214Proofs
