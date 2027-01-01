import Lax715214Proofs.Calm

/-! A disruptive merge forces a large subfamily into at most three
parts, apart from the branch of the chosen outside vertex. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y A B S D T : Vertices} {P Q L : Family} {x y : ℕ}

theorem same_supports (h : supports E S D = supports E S T) {t : ℕ} (a : t ∈ T) :
    ∃ d ∈ D, ∀ x ∈ S, ink E x d = ink E x t := by
  have b : hood E S t ∈ supports E S D := h.symm ▸ (mem_image_of_mem (hood E S) a)
  obtain ⟨d,m,e⟩ := mem_image.mp b
  refine ⟨_,m,fun x k => ?_⟩
  have eq : Adj E d x ↔ Adj E t x := by
    simpa [hood,k] using (show x ∈ hood E S d ↔ x ∈ hood E S t by rw [e])
  rw [ink_comm,ink_comm E x t]
  simp [ink,eq]

theorem Disturbs.witness (h : Disturbs E S T A B) (b : B ⊆ V) :
    ∃ x ∈ A, ∃ y ∈ B, ∀ D ∈ comps E (V \ S), nbhd E V D = S →
      supports E S D = supports E S T → y ∉ D → ∃ d ∈ D, ink E x d ≠ ink E y d := by
  obtain ⟨x,a,s,y,m,u⟩ := h
  refine ⟨_,a,_,m,?_⟩
  intro D g v e n
  rcases u with o|⟨t,k,r⟩
  · rw [← v] at s
    obtain ⟨_,_,d,l,p⟩ := mem_nbhd.mp s
    have q : ¬ Adj E y d := fun z => n (comp_step g l (mem_sdiff.mpr ⟨b m,o⟩) z.symm)
    exact ⟨_,l,by rw [ink_one.mpr p,ink_zero.mpr q];decide⟩
  by_cases ys : y ∈ S
  · obtain ⟨d,l,f⟩ := same_supports e k
    exact ⟨_,l,by rwa [f _ s,f _ ys]⟩
  rw [← v] at s
  obtain ⟨_,_,d,l,p⟩ := mem_nbhd.mp s
  have q : ¬ Adj E y d := fun z => n (comp_step g l (mem_sdiff.mpr ⟨b m,ys⟩) z.symm)
  exact ⟨_,l,by rw [ink_one.mpr p,ink_zero.mpr q];decide⟩

theorem crowd_pigeonhole {F : Family} (size : 1000000 ≤ L.card)
    (b : F.card ≤ 4) (m : ∀ D ∈ L, ∃ X ∈ F, (D ∩ X).Nonempty) :
    ∃ X ∈ F, 250000 ≤ (near L X).card := by
  have u : L ⊆ F.biUnion (near L) := by
    intro D d
    obtain ⟨X,x,k⟩ := m D d
    exact mem_biUnion.mpr ⟨_,x,mem_near.mpr ⟨d,k⟩⟩
  by_contra! h
  have le := (card_le_card u).trans (card_biUnion_le_card_mul F (near L) 249999
    (fun X x => Nat.le_of_lt_succ (h X x)))
  omega

theorem crowded (p : Parts (V \ T) P) (c : Calm E S T P) (a : A ∈ P) (b : B ∈ P)
    (h : Disturbs E S T A B) (w : Width E (merge P A B))
    (size : 1000000 ≤ L.card) (out : T ∉ L) (t : T ∈ comps E (V \ S))
    (l : ∀ D ∈ L, D ∈ comps E (V \ S) ∧ nbhd E V D = S ∧ supports E S D = supports E S T) :
    ∃ X ∈ P, Disjoint X S ∧ 250000 ≤ (near L X).card := by
  obtain ⟨x,hx,y,hy,f⟩ := h.witness ((p.sub b).trans sdiff_subset)
  let M := redSet E (merge P A B) (A ∪ B)
  let F := insert A (insert B M)
  have bound : F.card ≤ 4 := by
    have k : M.card ≤ 2 := w (mem_merge.mpr (.inl rfl))
    exact (card_insert_le _ _).trans (by have := card_insert_le B M; omega)
  have meet (D) (d : D ∈ L) : ∃ X ∈ F, (D ∩ X).Nonempty := by
    obtain ⟨g,n,e⟩ := l D d
    by_cases yd : y ∈ D
    · exact ⟨B,by simp [F],y,mem_inter.mpr ⟨yd,hy⟩⟩
    obtain ⟨v,u,diff⟩ := f _ g n e yd
    have ne : D ≠ T := fun eq => out (eq ▸ d)
    have r := comps_parts E (V \ S)
    obtain ⟨X,k,z⟩ := p.cover (mem_sdiff.mpr ⟨(mem_sdiff.mp (r.sub g u)).1,
      disjoint_left.mp (r.disj g t ne) u⟩)
    refine ⟨X,?_,v,mem_inter.mpr ⟨u,z⟩⟩
    by_cases xa : X = A
    · simp [F,xa]
    by_cases xb : X = B
    · simp [F,xb]
    have no : X ≠ A ∪ B := fun eq => xa (p.eq a k (eq.symm ▸ subset_union_left)).symm
    exact mem_insert_of_mem (mem_insert_of_mem (mem_redSet.mpr
      ⟨mem_merge.mpr (.inr ⟨k,xa,xb⟩),no,
        red_of_diff (mem_union_left _ hx) z (mem_union_right _ hy) z diff⟩))
  obtain ⟨X,k,r⟩ := crowd_pigeonhole size bound meet
  have xp : X ∈ P := by
    rcases mem_insert.mp k with rfl|u
    · exact a
    rcases mem_insert.mp u with rfl|v
    · exact b
    obtain ⟨z,ne,_⟩ := mem_redSet.mp v
    exact ((mem_merge.mp z).resolve_left ne).1
  refine ⟨_,xp,disjoint_left.mpr ?_,r⟩
  intro v m s
  obtain ⟨D,d⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 250000) r)
  obtain ⟨u,z,hz⟩ := mem_near.mp d
  exact (mem_sdiff.mp ((comps_parts _ _).sub (l D u).1 (mem_inter.mp hz).1)).2
    ((c xp m s).1 (mem_inter.mp hz).2)

end
end Lax715214Proofs
