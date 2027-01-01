import Lax715214Proofs.Crowd

/-! Edges between parts outside the boundary. W is the set of old
vertices outside the boundary. A broad part meets distinct components
of the graph on W. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def Separated (W : Vertices) (P : Family) :=
  ∀ ⦃X⦄, X ∈ P → ∀ ⦃x⦄, x ∈ X → x ∈ W → X ⊆ W

def Link (E : Edges) (X Y : Vertices) :=
  ∃ x ∈ X, ∃ y ∈ Y, Adj E x y

def Broad (E : Edges) (W X : Vertices) :=
  X ⊆ W ∧ ∀ D ∈ comps E W, ¬ X ⊆ D

def Across (E : Edges) (D X Y : Vertices) := Link E (D ∩ X) (D ∩ Y)

variable {E : Edges} {V W X Y Z U A B S D T : Vertices} {P Q L : Family} {x y : ℕ}

theorem Calm.separated (p : Parts V P) (h : Calm E S T P) : Separated (V \ S) P := by
  intro X a x u m y v
  exact mem_sdiff.mpr ⟨p.sub a v,fun s => (mem_sdiff.mp m).2 ((h a v s).1 u)⟩

theorem Separated.earlier (h : Separated W Q) (r : Refines P Q) : Separated W P := by
  intro X a x m u
  obtain ⟨Y,b,l⟩ := r a
  exact l.trans (h b (l m) u)

theorem Link.symm (h : Link E X Y) : Link E Y X := by
  obtain ⟨x,a,y,b,e⟩ := h
  exact ⟨_,b,_,a,e.symm⟩

theorem Link.mono (h : Link E X Y) (a : X ⊆ A) (b : Y ⊆ B) : Link E A B := by
  obtain ⟨x,m,y,n,e⟩ := h
  exact ⟨_,a m,_,b n,e⟩

theorem Link.split (h : Link E (X ∪ Y) Z) : Link E X Z ∨ Link E Y Z := by
  obtain ⟨x,m,y,n,e⟩ := h
  rcases mem_union.mp m with a|a
  · exact .inl ⟨_,a,_,n,e⟩
  exact .inr ⟨_,a,_,n,e⟩

theorem Broad.red (b : Broad E W X) (y : Y ⊆ W) (h : Link E X Y) : Red E X Y := by
  refine red_iff.mpr ⟨?_,h⟩
  obtain ⟨_,_,v,m,_⟩ := h
  obtain ⟨D,d,t⟩ := (comps_parts E W).cover (y m)
  obtain ⟨u,k,n⟩ := not_subset.mp (b.2 _ d)
  exact ⟨_,k,_,m,fun e => n (comp_step d t (b.1 k) e.symm)⟩

theorem Across.symm (h : Across E D X Y) : Across E D Y X := Link.symm h

theorem Across.link (h : Across E D X Y) : Link E X Y :=
  Link.mono h inter_subset_right inter_subset_right

theorem Across.left (h : Across E D X Y) : (D ∩ X).Nonempty := by
  obtain ⟨_,m,_⟩ := h
  exact ⟨_,m⟩

theorem Across.split (h : Across E D (X ∪ Y) Z) : Across E D X Z ∨ Across E D Y Z := by
  unfold Across at h
  rw [inter_union_distrib_left] at h
  exact h.split

theorem broad_of_two (d : D ∈ comps E W) (t : T ∈ comps E W) (ne : D ≠ T)
    (x : X ⊆ W) (a : (D ∩ X).Nonempty) (b : (T ∩ X).Nonempty) : Broad E W X := by
  obtain ⟨u,h⟩ := a
  obtain ⟨v,k⟩ := b
  have p := comps_parts E W
  exact ⟨x,fun _ z l => ne ((p.unique d z (mem_inter.mp h).1 (l (mem_inter.mp h).2)).trans
    (p.unique z t (l (mem_inter.mp k).2) (mem_inter.mp k).1))⟩

theorem Broad.not_single (h : Broad E W X) (a : X ∈ singles V) : False := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp a
  obtain ⟨_,d,t⟩ := (comps_parts E W).cover (h.1 (mem_singleton_self v))
  exact h.2 _ d (singleton_subset_iff.mpr t)

theorem Conn.exit (h : Conn E D) (a : (D ∩ X).Nonempty) (b : ¬ D ⊆ X) :
    Across E D X (D \ X) := by
  obtain ⟨u,m⟩ := a
  obtain ⟨v,t,n⟩ := not_subset.mp b
  obtain ⟨x,r,y,s,e,l,k⟩ := (h.2 _ (mem_inter.mp m).1 _ t).cut (mem_inter.mp m).2 n
  exact ⟨_,mem_inter.mpr ⟨r,l⟩,_,mem_inter.mpr ⟨s,mem_sdiff.mpr ⟨s,k⟩⟩,e⟩

theorem Broad.two (h : Broad E W X) (w : Width E P) (x : X ∈ P)
    (a : A ∈ redSet E P X) (b : B ∈ redSet E P X) (ne : A ≠ B)
    (z : Z ∈ P) (zw : Z ⊆ W) (e : Link E X Z) : Z = X ∨ Z = A ∨ Z = B := by
  by_cases k : Z = X
  · exact .inl k
  exact .inr (w.two x a b ne (mem_redSet.mpr ⟨z,k,h.red zw e⟩))

end
end Lax715214Proofs
