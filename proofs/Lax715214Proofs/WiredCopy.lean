import Lax715214Proofs.Recode

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E F : Edges} {V J X Y Z U A B D T S : Vertices} {P Q L K R M N : Family}
    {x y k : ℕ} {g f : Vertices → Vertices} {c : Seed}

theorem no_link_color (a : X.Nonempty) (b : Y.Nonempty) (h : ¬ Link E X Y) :
    color E X Y = {0} := by
  obtain ⟨_,u⟩ := a
  obtain ⟨_,v⟩ := b
  rw [nonred_color (fun r => h (red_iff.mp r).2) u v,
    ink_zero.mpr (fun k => h ⟨_,u,_,v,k⟩)]

namespace Wired

variable (h : Wired E S D J M R k g c)
include h

theorem dc : Disjoint D c.1 := h.fresh.mono_right (mem_seeds.mp h.mem).1

theorem dparts : Parts (D ∪ c.1) (startAt D c) :=
  (singles_parts _).union h.part h.dc

theorem code (u : K ⊆ roles M R) : Bij K (K.image g) g :=
  Bij.of_inj _ (fun _ _ x y => h.bij.inj (u x) (u y))

theorem subset (u : K ⊆ roles M R) : K.image g ⊆ c.2.1 :=
  image_subset_iff.mpr fun _ x => h.bij.mem (u x)

theorem dis : Disjoint (singles D) (M.image g) :=
  ((singles_parts _).apart h.part h.dc).mono_right (h.subset fun _ m => role_left _ m)

theorem copy_data (u : X ∈ singles D) (v : Y ∈ M) :
    color (trial E D c) X (g Y) = color E X Y := by
  have p := singles_parts D
  rw [no_link_color (p.ne u) (h.part.ne (h.bij.mem (role_left R v))),
    no_link_color (p.ne u) (h.exp.parts.ne v)]
  · exact fun z => h.exp.buffers _ v (z.mono (p.sub u) (Subset.refl _))
  rintro ⟨x,m,y,n,e⟩
  exact disjoint_left.mp h.exp.dis v ((h.row _ (p.sub u m) _ (role_left _ v) _ n).mp e).1

theorem copy_row (u : X ∈ singles D) (v : Y ∈ R) :
    color (trial E D c) X (g Y) = color E X Y := by
  obtain ⟨x,m,rfl⟩ := mem_image.mp u
  obtain ⟨⟨y,n⟩,_,_,z⟩ := h.exp.pins _ v
  obtain ⟨j,l⟩ := h.part.ne (h.bij.mem (role_right _ v))
  have eq (w) (a : w ∈ g Y) : ink (trial E D c) x w = ink E x y := by
    have e : Adj (trial E D c) x w ↔ Adj E x y := by
      rw [h.row x m Y (role_right _ v) w a]
      refine ⟨?_,fun b => ⟨v,y,n,b⟩⟩
      rintro ⟨_,t,k,r⟩
      exact Adj.symm (ink_one.mp ((uniform (z x m) n (mem_singleton_self _)
        k (mem_singleton_self _)).trans (ink_one.mpr r.symm)))
    simp [ink,e]
  rw [nonred_color (mt Red.symm (z x m)) (mem_singleton_self x) n]
  apply Subset.antisymm
  · intro i a
    obtain ⟨_,b,w,d,rfl⟩ := mem_color.mp a
    rw [mem_singleton.mp b]
    exact mem_singleton.mpr (eq w d)
  exact singleton_subset_iff.mpr (mem_color.mpr ⟨_,mem_singleton_self _,_,l,eq _ l⟩)

theorem copy_aux (u : X ∈ M) (v : Y ∈ M ∪ R) (ne : X ≠ Y) :
    color (trial E D c) (g X) (g Y) = color E X Y :=
  (h.aux _ (role_left _ u) _ (mem_insert_of_mem v) ne).trans (h.exp.data u v)

theorem encode : CopyOf E (trial E D c) D M (M.image g) R (R.image g) g g :=
  ⟨(singles_parts _).apart h.exp.parts h.exp.outside,h.dis,
    h.code (fun _ m => role_left _ m),h.code (fun _ m => role_right _ m),
    trial_core h.fresh h.mem,fun _ u _ v => (h.copy_data u v).subset,
    fun _ u _ v n => (h.copy_aux u (mem_union_left _ v) n).subset,
    fun _ u _ v => (h.copy_row u v).subset,fun _ u _ v =>
      (h.copy_aux u (mem_union_right _ v) (fun e => disjoint_left.mp h.exp.dis u (e.symm ▸ v))).subset⟩

theorem decode : ∃ f, (∀ X ∈ roles M R, f (g X) = X) ∧
    CopyOf (trial E D c) E D (M.image g) M (R.image g) R f f := by
  obtain ⟨f,_,e,_⟩ := h.bij.inverse
  have aux {K} (l : K ⊆ roles M R) : Bij (K.image g) K f := by
    obtain ⟨r,z,t,_⟩ := (h.code l).inverse
    apply z.congr
    intro X x
    obtain ⟨Y,y,rfl⟩ := mem_image.mp x
    exact (e Y (l y)).trans (t Y y).symm
  refine ⟨f,e,h.dis,h.encode.old,aux (fun _ m => role_left _ m),
    aux (fun _ m => role_right _ m),h.encode.core.symm,?_,?_,?_,?_⟩
  · intro X u Y v
    obtain ⟨Y,y,rfl⟩ := mem_image.mp v
    rw [e _ (role_left _ y),h.copy_data u y]
  · intro X u Y v n
    obtain ⟨X,x,rfl⟩ := mem_image.mp u
    obtain ⟨Y,y,rfl⟩ := mem_image.mp v
    rw [e _ (role_left _ x),e _ (role_left _ y),
      h.copy_aux x (mem_union_left _ y) (fun z => n (congrArg g z))]
  · intro X u Y v
    obtain ⟨Y,y,rfl⟩ := mem_image.mp v
    rw [e _ (role_right _ y),h.copy_row u y]
  intro X u Y v
  obtain ⟨X,x,rfl⟩ := mem_image.mp u
  obtain ⟨Y,y,rfl⟩ := mem_image.mp v
  rw [e _ (role_left _ x),e _ (role_right _ y),
    h.copy_aux x (mem_union_right _ y) (fun z => disjoint_left.mp h.exp.dis x (z.symm ▸ y))]

end Wired
end
end Lax715214Proofs
