import Lax715214Proofs.Steady

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

/-- With slot names unchanged, a projected merge cannot join two
mixed blocks. Consequently it leaves exterior blocks and the exterior
portions of mixed blocks unchanged. -/
theorem move_alternative (mv : Move P Q) (p : Parts V P) (m : Marked P X A)
    (eq : restrict P A = restrict Q A) :
    restrict P X = restrict Q X ∨
      (far P X = far Q X ∧ ∀ T ∈ P, ¬T ⊆ X → ∀ U ∈ Q, T ⊆ U → T \ X = U \ X) := by
  rcases mv with rfl|⟨B,b,D,d,ne,rfl⟩
  · exact .inl rfl
  by_cases bx : (B ∩ X).Nonempty
  · by_cases dx : (D ∩ X).Nonempty
    · right
      have side : B ⊆ X ∨ D ⊆ X := by
        rcases near_or_hidden (mem_near.mpr ⟨b,bx⟩) A with a|h
        · rcases near_or_hidden (mem_near.mpr ⟨d,dx⟩) A with c|h
          · have k : Join (restrict P A) (restrict (merge P B D) A) :=
              ⟨_,near_key a,_,near_key c,mt (p.key_inj a c).mp ne,
                restrict_merge_hit p b d (mem_near.mp a).2 (mem_near.mp c).2⟩
            have := k.card (p.arbitrary A)
            rw [eq] at this
            omega
          exact .inr (m.pure h)
        exact .inl (m.pure h)
      constructor
      · ext T
        rw [mem_far,mem_far,mem_merge]
        constructor
        · rintro ⟨t,h⟩
          exact ⟨.inr ⟨t,by rintro rfl;exact not_disjoint_iff_nonempty_inter.mpr bx h,
            by rintro rfl;exact not_disjoint_iff_nonempty_inter.mpr dx h⟩,h⟩
        rintro ⟨rfl|⟨t,_⟩,h⟩
        · exact False.elim (not_disjoint_iff_nonempty_inter.mpr bx (h.mono_left subset_union_left))
        exact ⟨t,h⟩
      intro T t n U u l
      rcases mem_merge.mp u with rfl|⟨u,_⟩
      · obtain ⟨x,hx⟩ := p.ne t
        rcases mem_union.mp (l hx) with hb|hd
        · obtain rfl := p.unique b t hb hx
          have le := side.resolve_left n
          ext x; have := fun h : x ∈ D => le h
          simp only [mem_sdiff,mem_union];tauto
        obtain rfl := p.unique d t hd hx
        have le := side.resolve_right n
        ext x; have := fun h : x ∈ B => le h
        simp only [mem_sdiff,mem_union];tauto
      rw [p.eq t u l]
    rw [merge_comm]
    exact .inl ((restrict_merge_miss P B dx).resolve_right (not_not.mpr b)).symm
  exact .inl ((restrict_merge_miss P D bx).resolve_right (not_not.mpr d)).symm

theorem upper_color (E : Edges) (T : Vertices) (u : U ⊆ V \ X) :
    color E T U = color E (mask E X (V \ X) (T ∩ X)) U ∪ color E (T \ X) U := by
  rw [color_mask E inter_subset_right u,← color_union,inter_and_rest]

theorem lower_color (E : Edges) (tv : T ⊆ V) (u : U ⊆ X) :
    color E T U = color E (T ∩ X) U ∪ color E (mask E (V \ X) X (T \ X)) U := by
  rw [color_mask E (sdiff_subset_sdiff tv Subset.rfl) u,← color_union,inter_and_rest]

theorem Stable.exterior_fixed (s : Stable E L V X D P Q) (kd : K ⊆ D)
    (q : Parts V Q)
    (eq : far P X = far Q X) (eq' : piece P K \ X = piece Q K \ X) :
    (redSet E (far P X) (piece P K)).card = (redSet E (far Q X) (piece Q K)).card := by
  rw [eq]
  congr 1
  unfold redSet
  apply filter_congr
  intro T t
  have n : piece P K ≠ T ↔ piece Q K ≠ T := by
    have d := (mem_far.mp t).2
    have imp {U : Vertices} (e : ¬(U ∩ X).Nonempty) : U \ X = U :=
      sdiff_eq_self_of_disjoint (by_contra fun k => e (not_disjoint_iff_nonempty_inter.mp k))
    by_cases h : (piece P K ∩ X).Nonempty
    · exact iff_of_true (fun l => not_disjoint_iff_nonempty_inter.mpr (l ▸ h) d)
        (fun l => not_disjoint_iff_nonempty_inter.mpr (l ▸ (s.meet kd).mp h) d)
    rw [imp h,imp (mt (s.meet kd).mpr h)] at eq'
    rw [eq']
  rw [ne_comm (a := T),ne_comm (a := T),n,Red,Red,upper_color E (piece P K) (marked_far q t),
    upper_color E (piece Q K) (marked_far q t),eq',(s.2 _ (mem_powerset.mpr kd)).1]

theorem Stable.hidden_fixed (s : Stable E L V X D P Q) (ad : A ⊆ D)
    (p : Parts V P) (q : Parts V Q) (xv : X ⊆ V) (a : Marked P X A) (b : Marked Q X A)
    (k : K ∈ restrict P A) (eq : restrict P X = restrict Q X) :
    (redSet E (hidden P X A) (piece P K)).card =
    (redSet E (hidden Q X A) (piece Q K)).card := by
  have z : K ∈ restrict Q A := s.keys ad ▸ k
  have kd := mem_powerset.mpr ((mem_powerset.mp (key_space _ _ (mem_insert_of_mem k))).trans ad)
  have f : piece P K ∩ X = piece Q K ∩ X := by
    rw [← piece_project p xv a.sub (mem_insert_of_mem k),
      ← piece_project q xv b.sub (mem_insert_of_mem z),eq]
  have e : hidden P X A = hidden Q X A := by rw [a.hidden_eq,b.hidden_eq,eq]
  rw [e]
  congr 1
  unfold redSet
  apply filter_congr
  intro T t
  have d := (mem_hidden.mp t).2.2
  have n := fun {R : Family} (r : Parts V R) (u : K ∈ restrict R A) =>
    show T ≠ piece R K from fun e => not_disjoint_iff_nonempty_inter.mpr
      (e.symm ▸ (mem_near.mp (r.key_piece u).1).2) d
  rw [and_iff_right (n p k),and_iff_right (n q z),Red,Red,
    lower_color E (T := piece P K) (flat_sub p (near_subset P K)) (b.pure t),
    lower_color E (T := piece Q K) (flat_sub q (near_subset Q K)) (b.pure t),f,(s.2 K kd).2.1]

end
end Lax715214Proofs
