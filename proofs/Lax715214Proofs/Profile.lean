import Lax715214Proofs.Trial

/-! The type of a branch. We use both positive and negative row
incidences to observe exact rectangle colors on output. Auxiliary
vertices carry their own labels. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}
variable {S D' J : Vertices} {bags : Family} {F G : Edges}

def pins (J : Vertices) : Edges := J.image fun j => (j,3*j+5)

def rowTags (E : Edges) (S D : Vertices) : Edges :=
  (D ×ˢ S).image fun t => (t.1,3*t.2 + ink E t.1 t.2)

def marks (E : Edges) (S D J : Vertices) : Edges :=
  pins J ∪ rowTags E S D ∪ (D.image fun x => (x,2))

def markSpace (S J : Vertices) :=
  insert 2 ((J.image fun j => 3*j+5) ∪
    ((S ×ˢ range 2).image fun t => 3*t.1 + t.2))

theorem ink_le_one (E : Edges) (x y : ℕ) : ink E x y ≤ 1 := by unfold ink;split <;> decide

theorem marks_sub (E : Edges) (S D J V : Vertices) :
    labels (marks E S D J) V ⊆ markSpace S J := by
  intro t h
  obtain ⟨x,_,a⟩ := mem_labels.mp h
  rcases mem_union.mp a with c|c
  · rcases mem_union.mp c with g|g
    · obtain ⟨u,hu,e⟩ := mem_image.mp g
      exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨_,hu,(Prod.mk.inj e).2⟩))
    obtain ⟨⟨u,v⟩,m,e⟩ := mem_image.mp g
    exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(v,ink E u v),
      mem_product.mpr ⟨(mem_product.mp m).2,mem_range.mpr (Nat.lt_succ_of_le (ink_le_one _ _ _))⟩,
      (Prod.mk.inj e).2⟩))
  obtain ⟨u,_,e⟩ := mem_image.mp c
  exact mem_insert.mpr (.inl (Prod.mk.inj e).2.symm)

theorem marks_aux (j : x ∈ J) : 3*x+5 ∈ labels (marks E S D J) X ↔ x ∈ X := by
  constructor
  · intro h
    obtain ⟨y,hy,b⟩ := mem_labels.mp h
    rcases mem_union.mp b with c|c
    · rcases mem_union.mp c with g|g
      · obtain ⟨z,_,e⟩ := mem_image.mp g
        obtain ⟨rfl,k⟩ := Prod.mk.inj e
        rwa [show x = z by omega]
      obtain ⟨⟨u,v⟩,_,e⟩ := mem_image.mp g
      have k : 3*v + ink E u v = 3*x+5 := (Prod.mk.inj e).2
      have := ink_le_one E u v
      omega
    obtain ⟨_,_,e⟩ := mem_image.mp c
    have k : 2 = 3*x+5 := (Prod.mk.inj e).2
    omega
  exact fun h => mem_labels.mpr ⟨x,h,mem_union_left _ (mem_union_left _ (mem_image_of_mem _ j))⟩

theorem marks_data : 2 ∈ labels (marks E S D J) X ↔ (X ∩ D).Nonempty := by
  constructor
  · intro h
    obtain ⟨y,hy,b⟩ := mem_labels.mp h
    rcases mem_union.mp b with c|c
    · rcases mem_union.mp c with g|g
      · obtain ⟨z,_,e⟩ := mem_image.mp g
        have k : 3*z+5 = 2 := (Prod.mk.inj e).2
        omega
      obtain ⟨⟨u,v⟩,m,e⟩ := mem_image.mp g
      exact ⟨_,mem_inter.mpr ⟨hy,(Prod.mk.inj e).1 ▸ (mem_product.mp m).1⟩⟩
    obtain ⟨u,m,e⟩ := mem_image.mp c
    exact ⟨_,mem_inter.mpr ⟨hy,(Prod.mk.inj e).1 ▸ m⟩⟩
  rintro ⟨x,hx⟩
  exact mem_labels.mpr ⟨_,(mem_inter.mp hx).1,mem_union_right _
    (mem_image_of_mem _ (mem_inter.mp hx).2)⟩

theorem marks_row {i : ℕ} (a : i ≤ 1) (s : y ∈ S) :
    3*y+i ∈ labels (marks E S D J) X ↔ i ∈ color E (X ∩ D) {y} := by
  constructor
  · intro h
    obtain ⟨x,hx,b⟩ := mem_labels.mp h
    rcases mem_union.mp b with c|c
    · rcases mem_union.mp c with g|g
      · obtain ⟨z,_,e⟩ := mem_image.mp g
        have k : 3*z+5 = 3*y+i := (Prod.mk.inj e).2
        omega
      obtain ⟨⟨u,v⟩,m,e⟩ := mem_image.mp g
      have k : 3*v + ink E u v = 3*y+i := (Prod.mk.inj e).2
      have := ink_le_one E u v
      rw [← show u = x from (Prod.mk.inj e).1] at hx
      rw [← show v = y by omega]
      exact mem_color.mpr ⟨_,mem_inter.mpr ⟨hx,(mem_product.mp m).1⟩,_,mem_singleton_self _,by omega⟩
    obtain ⟨_,_,e⟩ := mem_image.mp c
    have k : 2 = 3*y+i := (Prod.mk.inj e).2
    omega
  intro h
  obtain ⟨x,hx,z,hz,rfl⟩ := mem_color.mp h
  obtain rfl := mem_singleton.mp hz
  exact mem_labels.mpr ⟨x,(mem_inter.mp hx).1,mem_union_left _ (mem_union_right _
    (mem_image.mpr ⟨(x,z),mem_product.mpr ⟨(mem_inter.mp hx).2,s⟩,rfl⟩))⟩

def supports (E : Edges) (S D : Vertices) := D.image (hood E S)

def answers (E : Edges) (S D : Vertices) (bags : Family) (c : Seed) :=
  (solve (trial E D c) (marks E S D c.1) (D ∪ c.1) D bags (startAt D c)).biUnion stamps |>.filter
    (· ∈ stampPool (markSpace S c.1))

abbrev Profile := Family × Finset (Seed × Stamp)

def profile (E : Edges) (S J D : Vertices) (bags : Family) : Profile :=
  (supports E S D,(seeds S J).biUnion fun c =>
    (answers E S D bags c).image fun d => (c,d))

theorem profile_iff {c : Seed} {d : Stamp} :
    (c,d) ∈ (profile E S J D bags).2 ↔ c ∈ seeds S J ∧ d ∈ answers E S D bags c := by
  simp [profile]

end
end Lax715214Proofs
