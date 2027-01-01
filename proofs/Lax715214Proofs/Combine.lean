import Lax715214Proofs.Views

/-! Reconstruction of the parent's interior using only frames. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

def jointMatrix (E : Edges) (A B : Vertices) (f g : Frame) (K D : Vertices) :=
  (f.matrix (K ∩ A) (D ∩ A) ∪ color E (f.inside (K ∩ A)) (g.inside (D ∩ B))) ∪
  (color E (g.inside (K ∩ B)) (f.inside (D ∩ A)) ∪ g.matrix (K ∩ B) (D ∩ B))

def Combine (E : Edges) (V X Y A B : Vertices) (f g h : Frame) :=
  h.dust = mask E (X ∪ Y) (V \ (X ∪ Y)) (f.dust ∪ g.dust) ∧
  ∀ K ∈ h.addr,
    h.inside K = mask E (X ∪ Y) (V \ (X ∪ Y)) (f.inside (K ∩ A) ∪ g.inside (K ∩ B)) ∧
    h.tags K = f.tags (K ∩ A) ∪ g.tags (K ∩ B) ∧
    ∀ D ∈ h.addr, h.matrix K D = jointMatrix E A B f g K D

structure Joint (E L : Edges) (V W X Y A B : Vertices) (Q : Family) (f g h : Frame) : Prop where
  parts : Parts W Q
  sub : X ∪ Y ⊆ V
  dis : Disjoint X Y
  left : Marked Q X A
  right : Marked Q Y B
  first : View E L V X A Q f
  second : View E L V Y B Q g
  keys : h.keys = restrict Q (A ∪ B)

namespace Joint

variable (s : Joint E L V W X Y A B Q f g h)
include s

theorem swap : Joint E L V W Y X B A Q g f h :=
  ⟨s.parts,by rw [union_comm];exact s.sub,s.dis.symm,s.right,s.left,s.second,s.first,
    by rw [union_comm];exact s.keys⟩

theorem xv : X ⊆ V := subset_union_left.trans s.sub

theorem addr (k : K ∈ h.addr) : K ∩ A ∈ f.addr :=
  addr_sub s.first.keys s.keys subset_union_left k

theorem part (k : K ∈ h.addr) : piece Q (K ∩ A) ∩ X = piece Q K ∩ X :=
  side_key s.parts s.left (s.dis.mono_right s.right.sub) s.keys k

theorem inside (k : K ∈ h.addr) :
    f.inside (K ∩ A) = mask E X (V \ X) (piece Q K ∩ X) := by
  rw [s.first.core _ (s.addr k),s.part k]

theorem tags (k : K ∈ h.addr) : f.tags (K ∩ A) = labels L (piece Q K ∩ X) := by
  rw [s.first.paint _ (s.addr k),s.part k]

theorem rect (k : K ∈ h.addr) (l : D ∈ h.addr) :
    f.matrix (K ∩ A) (D ∩ A) = color E (piece Q K ∩ X) (piece Q D ∩ X) := by
  rw [s.first.rect _ (s.addr k) _ (s.addr l),s.part k,s.part l]

theorem cross (k : K ∈ h.addr) (l : D ∈ h.addr) :
    color E (f.inside (K ∩ A)) (g.inside (D ∩ B)) = color E (piece Q K ∩ X) (piece Q D ∩ Y) := by
  rw [s.inside k,s.swap.inside l]
  exact color_masks E inter_subset_right inter_subset_right (diff_sub s.swap.xv s.dis.symm)
    (diff_sub s.xv s.dis)

theorem matrix (k : K ∈ h.addr) (l : D ∈ h.addr) :
    jointMatrix E A B f g K D = color E (piece Q K ∩ (X ∪ Y)) (piece Q D ∩ (X ∪ Y)) := by
  rw [jointMatrix,s.rect k l,s.swap.rect k l,s.cross k l,s.swap.cross k l,
    inter_union_distrib_left,inter_union_distrib_left,color_union,color_union_right,color_union_right]

theorem support (k : K ∈ h.addr) :
    mask E (X ∪ Y) (V \ (X ∪ Y)) (f.inside (K ∩ A) ∪ g.inside (K ∩ B)) =
    mask E (X ∪ Y) (V \ (X ∪ Y)) (piece Q K ∩ (X ∪ Y)) := by
  rw [s.inside k,s.swap.inside k,inter_union_distrib_left]
  exact mask_fold_union E _ inter_subset_right (diff_anti _ subset_union_left)
    inter_subset_right (diff_anti _ subset_union_right)

theorem dust :
    mask E (X ∪ Y) (V \ (X ∪ Y)) (f.dust ∪ g.dust) =
    mask E (X ∪ Y) (V \ (X ∪ Y)) (flat (hidden Q (X ∪ Y) (A ∪ B))) := by
  rw [s.first.dust,s.second.dust,s.left.hidden_union s.right s.dis,flat_union]
  exact mask_fold_union E _ s.left.flat (diff_anti _ subset_union_left)
    s.right.flat (diff_anti _ subset_union_right)

theorem combine : Combine E V X Y A B f g h ↔ View E L V (X ∪ Y) (A ∪ B) Q h := by
  unfold Combine
  simp only [s.dust]
  constructor
  · rintro ⟨u,v⟩
    refine ⟨s.keys,fun K k => (v K k).1.trans (s.support k),fun K k => ?_,
      fun K k D l => ((v K k).2.2 D l).trans (s.matrix k l),u⟩
    rw [(v K k).2.1,s.tags k,s.swap.tags k,inter_union_distrib_left,labels_union]
  intro v
  refine ⟨v.dust,fun K k => ⟨(v.core K k).trans (s.support k).symm,?_,
    fun D l => (v.rect K k D l).trans (s.matrix k l).symm⟩⟩
  rw [v.paint K k,s.tags k,s.swap.tags k,inter_union_distrib_left,labels_union]

end Joint
end
end Lax715214Proofs
