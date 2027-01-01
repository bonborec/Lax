import Lax715214Proofs.Frames

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

/-- Read the local data via a larger partition. The ambient set W may
also be an intermediate node of a binary refinement. -/
structure View (E L : Edges) (V X A : Vertices) (Q : Family) (f : Frame) : Prop where
  keys : f.keys = restrict Q A
  core : ∀ K ∈ f.addr, f.inside K = mask E X (V \ X) (piece Q K ∩ X)
  paint : ∀ K ∈ f.addr, f.tags K = labels L (piece Q K ∩ X)
  rect : ∀ K ∈ f.addr, ∀ D ∈ f.addr,
    f.matrix K D = color E (piece Q K ∩ X) (piece Q D ∩ X)
  dust : f.dust = mask E X (V \ X) (flat (hidden Q X A))

theorem view_iff (p : Parts W Q) (xw : X ⊆ W) (m : Marked Q X A) :
    View E L V X A Q f ↔ Inside E L V X A (restrict Q X) f := by
  have eq (z : f.keys = restrict Q A) (K) (k : K ∈ f.addr) :
      piece (restrict Q X) K = piece Q K ∩ X := by
    unfold Frame.addr at k
    rw [z] at k
    exact piece_project p xw m.sub k
  constructor
  · intro l
    refine ⟨l.keys.trans (restrict_restrict Q m.sub).symm,fun K k => ?_,fun K k => ?_,
      fun K k D d => ?_,by rw [← m.hidden_eq,l.dust]⟩
    · rw [eq l.keys K k,l.core K k]
    · rw [eq l.keys K k,l.paint K k]
    · rw [eq l.keys K k,eq l.keys D d,l.rect K k D d]
  intro l
  have e := l.keys.trans (restrict_restrict _ m.sub)
  refine ⟨e,fun K k => ?_,fun K k => ?_,fun K k D d => ?_,by rw [m.hidden_eq,l.dust]⟩
  · rw [l.core K k,eq e K k]
  · rw [l.paint K k,eq e K k]
  · rw [l.rect K k D d,eq e K k,eq e D d]

theorem record_view (E L : Edges) (V X A : Vertices) (Q : Family) (c : Vertices → ℕ) :
    View E L V X A Q (record E L V X A Q c) :=
  ⟨rfl,fun _ k => cell_tab _ k,fun _ k => cell_tab _ k,
    fun _ k _ d => cell_tab _ (mem_product.mpr ⟨k,d⟩),rfl⟩

theorem addr_key (eq : f.keys = restrict Q A) (t : T ∈ near Q A) : T ∩ A ∈ f.addr :=
  mem_insert_of_mem (eq.symm ▸ near_key t)

theorem addr_empty (f : Frame) : (∅ : Vertices) ∈ f.addr := mem_insert_self _ _

theorem addr_of_key (k : K ∈ f.keys) : K ∈ f.addr := mem_insert_of_mem k

theorem addr_sub (l : f.keys = restrict Q A) (r : h.keys = restrict Q B)
    (ab : A ⊆ B) (k : K ∈ h.addr) : K ∩ A ∈ f.addr := by
  by_cases n : (K ∩ A).Nonempty
  · have m : K ∈ h.keys := (mem_insert.mp k).resolve_left (by rintro rfl;simp at n)
    have z := restrict_part m n
    rw [r,restrict_restrict _ ab,← l] at z
    exact addr_of_key z
  rw [not_nonempty_iff_eq_empty.mp n]
  exact addr_empty _

theorem piece_empty_or (p : Parts W Q) (eq : f.keys = restrict Q A) (k : K ∈ f.addr) :
    K = ∅ ∨ (piece Q K ∈ near Q A ∧ piece Q K ∩ A = K) := by
  rcases mem_insert.mp k with e|m
  · exact .inl e
  exact .inr (p.key_piece (eq ▸ m))

theorem piece_sub (p : Parts W Q) (eq : f.keys = restrict Q A) (k : K ∈ f.addr) :
    piece Q K ⊆ W := by
  rcases piece_empty_or p eq k with rfl|⟨t,_⟩
  · simp
  exact p.sub (mem_near.mp t).1

theorem side_key (p : Parts W Q) (m : Marked Q X A) (d : Disjoint X B)
    (eq : h.keys = restrict Q (A ∪ B)) (k : K ∈ h.addr) :
    piece Q (K ∩ A) ∩ X = piece Q K ∩ X := by
  rcases piece_empty_or p eq k with rfl|⟨t,u⟩
  · simp
  by_cases n : (piece Q K ∩ X).Nonempty
  · have a := (m.meets d t).mpr n
    have e : K ∩ A = piece Q K ∩ A := by
      conv_lhs => rw [← u,key_inter _ subset_union_left]
    rw [e,p.piece_key a]
  have z : K ∩ A = ∅ := by
    rw [← u,key_inter _ subset_union_left]
    exact not_nonempty_iff_eq_empty.mp fun g =>
      n (g.mono (inter_subset_inter Subset.rfl m.sub))
  rw [z,piece_empty,empty_inter,not_nonempty_iff_eq_empty.mp n]

theorem flat_sub (p : Parts W Q) (m : P ⊆ Q) : flat P ⊆ W := by
  intro x hx
  obtain ⟨T,t,xt⟩ := mem_flat.mp hx
  exact p.sub (m t) xt

theorem flat_far (p : Parts V Q) (X : Vertices) : flat (far Q X) ⊆ V \ X := by
  intro x hx
  obtain ⟨T,t,xt⟩ := mem_flat.mp hx
  exact marked_far p t xt

theorem Marked.flat (m : Marked Q X A) : flat (hidden Q X A) ⊆ X := by
  intro x hx
  obtain ⟨T,t,xt⟩ := mem_flat.mp hx
  exact m.pure t xt

theorem flat_union (P Q : Family) : flat (P ∪ Q) = flat P ∪ flat Q := by
  simp [flat,union_biUnion]

theorem diff_sub (xv : X ⊆ V) (d : Disjoint X Y) : X ⊆ V \ Y :=
  fun _ h => mem_sdiff.mpr ⟨xv h,disjoint_left.mp d h⟩

theorem diff_anti (V : Vertices) (xy : X ⊆ Y) : V \ Y ⊆ V \ X :=
  sdiff_subset_sdiff Subset.rfl xy

end
end Lax715214Proofs
