import Lax715214Proofs.Away

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

def Clean (E : Edges) (Q : Family) (X A : Vertices) : Prop :=
  ∀ T ∈ hidden Q X A, ∀ U ∈ far Q X, ¬ Red E T U

theorem uniform_grid (a : ∀ x ∈ T, ¬ Red E {x} U) (b : ∀ y ∈ U, ¬ Red E T {y}) :
    ¬Red E T U := by
  intro r
  obtain ⟨⟨x,hx,y,hy,n⟩,⟨u,hu,v,hv,e⟩⟩ := red_iff.mp r
  have eq := uniform (a x hx) (mem_singleton_self _) hy (mem_singleton_self _) hv
  have eq' := uniform (b v hv) hx (mem_singleton_self _) hu (mem_singleton_self _)
  rw [ink_zero.mpr n,eq',ink_one.mpr e] at eq
  contradiction

theorem red_mask_vertex (le : U ⊆ Y) (e : hood E Y x = hood E Y y) :
    Red E {x} U ↔ Red E {y} U := by
  have eq : color E {x} U = color E {y} U := by
    ext k
    simp only [mem_color,mem_singleton,exists_eq_left]
    exact exists_congr fun z => and_congr_right fun h => by rw [hood_iff.mp e _ (le h)]
  unfold Red; rw [eq]

theorem Clean.of_dust (p : Parts V Q) (c : Clean E Q X A) (u : U ∈ far Q X)
    (hx : x ∈ mask E X (V \ X) (flat (hidden Q X A))) : ¬ Red E {x} U := by
  obtain ⟨_,y,hy,e⟩ := mem_mask.mp hx
  obtain ⟨T,t,yt⟩ := mem_flat.mp hy
  exact fun r => c _ t _ u (((red_mask_vertex (marked_far p u) e).mpr r).mono
    (singleton_subset_iff.mpr yt) Subset.rfl)

namespace Joint

variable (s : Joint E L V V X Y A B Q f g h)
    (out : Outside E V (X ∪ Y) Q h)
include s out

theorem far_color (k : K ∈ far h.keys A) (u : x ∈ f.dust) :
    Red E {x} (attachment E V X B g h K) ↔ Red E {x} (piece Q K) := by
  have w := (mem_far.mp (s.far_key k)).2
  rw [s.attached out (addr_of_key (mem_far.mp k).1),sdiff_eq_self_of_disjoint w]
  rw [s.first.dust] at u
  exact red_mask_right (singleton_subset_iff.mpr ((mask_side _ _ _ _) u))
    (marked_far s.parts (s.far_key k))

theorem apart (c : Clean E Q X A) : Apart E V X A B f g h := by
  intro K k x u r
  have a := (s.far_color out k u).mp r
  rw [s.first.dust] at u
  exact c.of_dust s.parts (s.far_key k) u a

theorem clean (a : Apart E V X A B f g h) (u : Bound E X A Q f) (v : Bound E Y B Q g)
    (t : T ∈ hidden Q X A) (z : U ∈ near Q (X ∪ Y)) (y : U ∈ far Q X) : ¬Red E T U := by
  refine uniform_grid (fun x hx => ?_) (fun b hb => u.uniform _ t _ (mem_flat.mpr ⟨U,y,hb⟩))
  rcases near_or_hidden z (A ∪ B) with l|m
  · have key := s.far_rep y l
    have xd : x ∈ f.dust := by
      rw [s.first.dust]
      exact mask_sub _ _ s.left.flat (mem_flat.mpr ⟨T,t,hx⟩)
    rw [← s.parts.piece_key l,← s.far_color out key xd]
    exact a _ key _ xd
  rw [s.left.hidden_union s.right s.dis] at m
  have b := (mem_union.mp m).resolve_left fun b => near_not_far (mem_far.mp b).1 y
  exact fun r => v.uniform _ b _ (mem_flat.mpr ⟨T,s.left.hidden_far s.dis t,hx⟩) r.symm

end Joint

theorem red_union (E : Edges) (P Q : Family) (T : Vertices) :
    redSet E (P ∪ Q) T = redSet E P T ∪ redSet E Q T := by
  ext; simp only [mem_redSet,mem_union];tauto

theorem red_card_union (E : Edges) (d : Disjoint P Q) (T : Vertices) :
    (redSet E (P ∪ Q) T).card = (redSet E P T).card + (redSet E Q T).card := by
  rw [red_union,card_union_of_disjoint (d.mono (redSet_sub _ _ _) (redSet_sub _ _ _))]

theorem red_mono_set (E : Edges) (T : Vertices) (l : P ⊆ Q) :
    redSet E P T ⊆ redSet E Q T :=
  fun _ h => by obtain ⟨m,n,r⟩ := mem_redSet.mp h; exact mem_redSet.mpr ⟨l m,n,r⟩

theorem red_none (h : ∀ U ∈ P, ¬Red E T U) : redSet E P T = ∅ := by
  ext U
  simp only [mem_redSet,notMem_empty,iff_false]
  exact fun ⟨m,_,r⟩ => h _ m r

theorem count_visible (E : Edges) (Q : Family) (X A T : Vertices) (a : A ⊆ X) :
    (redSet E (near Q X) T).card =
      (redSet E (hidden Q X A) T).card + (redSet E (near Q A) T).card := by
  have eq : near Q X = hidden Q X A ∪ near Q A := by
    refine Subset.antisymm (fun _ h => mem_union.mpr (near_or_hidden h A).symm)
      (union_subset (far_subset _ _) (near_mono Q a))
  have d : Disjoint (hidden Q X A) (near Q A) := disjoint_left.mpr fun _ => hidden_not_near
  rw [eq,red_card_union _ d]

end
end Lax715214Proofs
