import Lax715214Proofs.Credit

/-! Forgetting anchors. The newly hidden pieces are exactly the old
slots that do not meet the smaller set of anchors. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

theorem Marked.more (m : Marked Q X B) (ba : B ⊆ A) (ax : A ⊆ X) :
    Marked Q X A := by
  refine ⟨ax,?_⟩
  intro T t
  obtain ⟨u,n,d⟩ := mem_hidden.mp t
  exact m.pure (mem_hidden.mpr ⟨u,n,d.mono_right ba⟩)

theorem hidden_add_drop (ax : A ⊆ X) (ba : B ⊆ A) (Q : Family) :
    hidden Q X B = hidden Q X A ∪ hidden Q A B := by
  ext T
  simp only [mem_union,mem_hidden]
  constructor
  · rintro ⟨u,n,d⟩
    rcases near_or_far u A with z|z
    · exact .inr ⟨u,(mem_near.mp z).2,d⟩
    exact .inl ⟨u,n,(mem_far.mp z).2⟩
  · rintro (⟨u,n,d⟩|⟨u,n,d⟩)
    · exact ⟨u,n,d.mono_right ba⟩
    exact ⟨u,n.mono (inter_subset_inter Subset.rfl ax),d⟩

theorem drop_disj (Q : Family) (X A B : Vertices) : Disjoint (hidden Q X A) (hidden Q A B) :=
  disjoint_left.mpr fun _ t u => hidden_not_near t (mem_far.mp u).1

theorem drop_sub (ax : A ⊆ X) (ba : B ⊆ A) (u : U ∈ hidden Q A B) :
    U ∈ hidden Q X B := by rw [hidden_add_drop ax ba]; exact mem_union_right _ u

theorem dropped_key (eq : f.keys = restrict Q A) (u : U ∈ hidden Q A B) :
    U ∩ A ∈ far f.keys B :=
  mem_far.mpr ⟨eq.symm ▸ near_key (mem_far.mp u).1,(mem_far.mp u).2.mono_left inter_subset_left⟩

theorem key_dropped (p : Parts W Q) (eq : f.keys = restrict Q A) (ba : B ⊆ A)
    (k : K ∈ far f.keys B) : piece Q K ∈ hidden Q A B := by
  obtain ⟨m,l⟩ := mem_far.mp k
  obtain ⟨a,e⟩ := p.key_piece (eq ▸ m : K ∈ restrict Q A)
  exact mem_far.mpr ⟨a,disjoint_left.mpr fun x hx b =>
    disjoint_left.mp l (e ▸ mem_inter.mpr ⟨hx,ba b⟩) b⟩

theorem drop_piece (p : Parts W Q) (av : A ⊆ W) (eq : f.keys = restrict Q A)
    (r : g.keys = restrict f.keys B) (ba : B ⊆ A) (k : K ∈ g.addr) :
    piece f.keys K ∈ f.addr ∧ piece Q (piece f.keys K) = piece Q K := by
  rcases mem_insert.mp k with rfl|k
  · simp only [piece_empty];exact ⟨addr_empty _,trivial⟩
  have q : Parts A f.keys := eq.symm ▸ p.project av
  obtain ⟨n,l⟩ := q.key_piece (r ▸ k : K ∈ restrict f.keys B)
  have a := (mem_near.mp n).1
  refine ⟨addr_of_key a,?_⟩
  have m : K ∈ restrict Q B := by rw [r,eq,restrict_restrict _ ba] at k;exact k
  obtain ⟨T,t,rfl⟩ := key_near m
  have h := near_mono Q ba t
  have l' : piece f.keys (T ∩ B) = T ∩ A := by
    have z := q.piece_key
      (show T ∩ A ∈ near f.keys B from mem_near.mpr
        ⟨eq.symm ▸ near_key h,by rw [key_inter _ ba];exact (mem_near.mp t).2⟩)
    rwa [key_inter _ ba] at z
  rw [l',p.piece_key h,p.piece_key t]

theorem keys_above (p : Parts V Q) (ax : A ⊆ V) (eq : f.keys = restrict Q A)
    (ba : B ⊆ A) (t : T ∈ near Q B) :
    piece f.keys (T ∩ B) = T ∩ A := by
  have z := (p.project ax).piece_key (key_project ba t)
  rw [key_inter _ ba] at z
  rw [eq,z]

theorem drop_dust (p : Parts W Q) (m : Marked Q X B) (ax : A ⊆ X) (ba : B ⊆ A)
    (v : View E L V X A Q f) :
    (far f.keys B).biUnion f.inside = mask E X (V \ X) (flat (hidden Q A B)) := by
  have u (K) (k : K ∈ far f.keys B) :
      f.inside K = mask E X (V \ X) (piece Q K) := by
    rw [v.core _ (addr_of_key (mem_far.mp k).1),inter_eq_left.mpr
      (m.pure (drop_sub ax ba (key_dropped p v.keys ba k)))]
  rw [flat,mask_biUnion]
  ext x
  simp only [mem_biUnion,id_eq]
  constructor
  · rintro ⟨K,k,h⟩
    exact ⟨_,key_dropped p v.keys ba k,(u K k) ▸ h⟩
  · rintro ⟨T,t,h⟩
    have d := dropped_key v.keys t
    exact ⟨_,d,by rw [u _ d,p.piece_key (mem_far.mp t).1];exact h⟩

def Forget (B : Vertices) (f g : Frame) :=
  g.keys = restrict f.keys B ∧
  g.dust = f.dust ∪ (far f.keys B).biUnion f.inside ∧
  ∀ K ∈ g.addr, g.inside K = f.inside (piece f.keys K) ∧
    g.tags K = f.tags (piece f.keys K) ∧
    ∀ D ∈ g.addr, g.matrix K D = f.matrix (piece f.keys K) (piece f.keys D)

theorem forget_iff (p : Parts W Q) (xw : X ⊆ W) (m : Marked Q X B) (ax : A ⊆ X) (ba : B ⊆ A)
    (v : View E L V X A Q f) :
    Forget B f g ↔ View E L V X B Q g := by
  have keys : restrict f.keys B = restrict Q B := by rw [v.keys,restrict_restrict _ ba]
  have z : f.dust ∪ (far f.keys B).biUnion f.inside = mask E X (V \ X) (flat (hidden Q X B)) := by
    rw [v.dust,drop_dust p m ax ba v,hidden_add_drop ax ba,flat_union,mask_union]
  constructor
  · rintro ⟨r,u,l⟩
    have help := fun K (k : K ∈ g.addr) => drop_piece p (ax.trans xw) v.keys r ba k
    refine ⟨r.trans keys,fun K k => ?_,fun K k => ?_,fun K k D d => ?_,u.trans z⟩
    · rw [(l K k).1,v.core _ (help K k).1,(help K k).2]
    · rw [(l K k).2.1,v.paint _ (help K k).1,(help K k).2]
    rw [(l K k).2.2 _ d,v.rect _ (help K k).1 _ (help D d).1,(help K k).2,(help D d).2]
  intro w
  have r := w.keys.trans keys.symm
  have help := fun K (k : K ∈ g.addr) => drop_piece p (ax.trans xw) v.keys r ba k
  refine ⟨r,w.dust.trans z.symm,fun K k => ⟨?_,?_,fun D d => ?_⟩⟩
  · rw [w.core K k,v.core _ (help K k).1,(help K k).2]
  · rw [w.paint K k,v.paint _ (help K k).1,(help K k).2]
  rw [w.rect K k D d,v.rect _ (help K k).1 _ (help D d).1,(help K k).2,(help D d).2]

end
end Lax715214Proofs
