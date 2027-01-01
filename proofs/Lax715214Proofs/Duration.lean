import Lax715214Proofs.Slow

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}
variable {H : History E V} {M : Vertices} {i j : ℕ}

theorem mask_eq_empty (E : Edges) (Y : Vertices) (l : T ⊆ X) :
    mask E X Y T = ∅ ↔ T = ∅ := by
  constructor
  · intro h
    exact subset_empty.mp (h ▸ mask_sub E Y l)
  rintro rfl; exact mask_empty _ _ _

theorem dust_empty (p : Parts V P) (m : Marked P X A) (E : Edges) :
    mask E X (V \ X) (flat (hidden P X A)) = ∅ ↔ hidden P X A = ∅ := by
  rw [mask_eq_empty _ _ m.flat]
  constructor
  · intro eq
    ext T
    simp only [notMem_empty,iff_false]
    intro t
    obtain ⟨x,hx⟩ := p.ne (mem_hidden.mp t).1
    have := mem_flat.mpr ⟨T,t,hx⟩
    rw [eq] at this
    exact notMem_empty _ this
  rintro e
  simp [e,flat]

theorem Stable.pure (s : Stable E L V X D P Q) (p : Parts V P) (q : Parts V Q)
    (kd : K ⊆ D) : piece P K ⊆ X ↔ piece Q K ⊆ X := by
  have a : piece P K ⊆ V := flat_sub p (near_subset _ _)
  have b : piece Q K ⊆ V := flat_sub q (near_subset _ _)
  rw [← sdiff_eq_empty_iff_subset,← sdiff_eq_empty_iff_subset,
    ← mask_eq_empty E X (sdiff_subset_sdiff a (Subset.refl X)),
    ← mask_eq_empty E X (sdiff_subset_sdiff b (Subset.refl X)),
    (s.2 _ (mem_powerset.mpr kd)).2.1]

theorem total_count (E : Edges) (P : Family) (T X A : Vertices) (ax : A ⊆ X) :
    (redSet E P T).card = (redSet E (hidden P X A) T).card +
      (redSet E (near P A) T).card + (redSet E (far P X) T).card := by
  have eq : near P X ∪ far P X = P :=
    Subset.antisymm (union_subset (near_subset _ _) (far_subset _ _))
      fun _ h => mem_union.mpr (near_or_far h X)
  have d : Disjoint (near P X) (far P X) := disjoint_left.mpr fun _ => near_not_far
  rw [← count_visible _ _ _ _ _ ax,← red_card_union E d,eq]

theorem Early.early (e : Early H X M i) (xv : X ⊆ V) (a : Anchors H X A)
    (h : (hidden (H.part j) X A).Nonempty) : j ≤ i := by
  by_contra! ji
  have l := ((H.refines ji.le).restrict X).card
    ((H.parts i).project xv) ((H.parts j).project xv)
  exact (a.many j h).not_ge (l.trans e.late)

theorem Early.budget_plus (e : Early H X M i) (xv : X ⊆ V) (a : Anchors H X A)
    (h : (hidden (H.part j) X A).Nonempty) (k : K ∈ restrict (H.part j) A) :
    budget E (H.part j) X A K + (redSet E (near (H.part j) A) (piece (H.part j) K)).card +
      (redSet E (far (H.part j) X) (piece (H.part j) K)).card = 2 := by
  obtain ⟨T,t,rfl⟩ := key_near k
  rw [budget_eq (H.parts j) t,(H.parts j).piece_key t]
  have z := total_count E (H.part j) T X A a.sub
  have w := H.width j (mem_near.mp t).1
  by_cases tx : T ⊆ X
  · rw [if_pos ⟨tx,h⟩];omega
  have l := (e.mixed j (e.early xv a h) _ (mem_near.mp t).1
    (mem_near.mp (near_mono _ a.sub t)).2 tx).2
  rw [if_neg (fun m => tx m.1)]
  omega

theorem Early.exterior (e : Early H X M i) (xv : X ⊆ V) (a : Anchors H X A)
    (h : (hidden (H.part j) X A).Nonempty) (t : T ∈ near (H.part j) A) (tx : T ⊆ X) :
    redSet E (far (H.part j) X) T ⊆ near (H.part j) (A ∪ M) := by
  intro U r
  obtain ⟨f,_,red⟩ := mem_redSet.mp r
  obtain ⟨u,d⟩ := mem_far.mp f
  have z := e.cross j (e.early xv a h) _ (mem_near.mp t).1 tx _ u d red
  exact near_mono _ subset_union_right (mem_near.mpr ⟨u,z.2⟩)

theorem Early.same_credit (e : Early H X M i) (xv : X ⊆ V) (a : Anchors H X A)
    (s : Quiet E L V X A (A ∪ M) (H.part j) (H.part (j+1))) (k : K ∈ restrict (H.part j) A) :
    budget E (H.part j) X A K = budget E (H.part (j+1)) X A K := by
  have p := H.parts j
  have q := H.parts (j+1)
  have m := a.marked j
  have n := a.marked (j+1)
  have eq := s.1.keys (show A ⊆ A ∪ M from subset_union_left)
  have k' : K ∈ restrict (H.part (j+1)) A := eq ▸ k
  have u := (p.key_piece k).1
  have v := (q.key_piece k').1
  have kd : K ⊆ A ∪ M := (mem_powerset.mp (key_space _ _ (mem_insert_of_mem k))).trans subset_union_left
  have iff : hidden (H.part j) X A = ∅ ↔ hidden (H.part (j+1)) X A = ∅ := by
    rw [← dust_empty p m E,← dust_empty q n E,s.2.1]
  by_cases z : hidden (H.part j) X A = ∅
  · rw [(budget_ok p (H.width _) X A).empty z,(budget_ok q (H.width _) X A).empty (iff.mp z)]
  have l := nonempty_iff_ne_empty.mpr z
  have r := nonempty_iff_ne_empty.mpr (mt iff.mpr z)
  have old := e.budget_plus xv a l k
  have new := e.budget_plus xv a r k'
  have vis := s.1.visible subset_union_left p q k
  have pure := s.1.pure p q kd
  by_cases tx : piece (H.part j) K ⊆ X
  · have farEq := s.1.exterior kd p q (mem_near.mp (near_mono _ a.sub u)).2
      (e.exterior xv a l u tx) (e.exterior xv a r v (pure.mp tx))
    omega
  rcases move_alternative (H.move j) p m eq with hx|⟨hf,ho⟩
  · have fixed := s.1.hidden_fixed subset_union_left p q xv m n k hx
    have c := (budget_ok p (H.width _) X A).mixed _ u tx
    have d := (budget_ok q (H.width _) X A).mixed _ v (mt pure.mpr tx)
    rw [(p.key_piece k).2] at c
    rw [(q.key_piece k').2] at d
    exact c.trans (fixed.trans d.symm)
  have diff := ho _ (mem_near.mp u).1 tx _ (mem_near.mp v).1 ((H.refines (Nat.le_succ j)).piece K)
  have farEq := s.1.exterior_fixed kd q hf diff
  omega

theorem Early.same (e : Early H X M i) (xv : X ⊆ V) (a : Anchors H X A)
    (s : Quiet E L V X A (A ∪ M) (H.part j) (H.part (j+1))) :
    record E L V X A (H.part j) (budget E (H.part j) X A) =
      record E L V X A (H.part (j+1)) (budget E (H.part (j+1)) X A) := by
  apply s.record_eq subset_union_left
  intro K k
  rcases mem_insert.mp k with rfl|k
  · simp [budget]
  exact e.same_credit xv a s k

end
end Lax715214Proofs
