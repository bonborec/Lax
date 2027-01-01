import Lax715214Proofs.Bijection

/-! Reading a labeled terminal trigraph. We retain all numberings of
its (at most four) vertices, so that comparing answers requires no
canonical choice. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}
variable {S D' J : Vertices} {bags : Family} {F G : Edges}

abbrev Stamp := Vertices × Table ℕ × Table (ℕ × ℕ)

def stamp (f : Frame) (k : ℕ → Vertices) : Stamp :=
  let I := range f.keys.card
  (I,tab I (fun i => f.tags (k i)),tab (I ×ˢ I) (fun u => f.matrix (k u.1) (k u.2)))

def orders (f : Frame) :=
  (choices 4 (range 4 ×ˢ f.keys)).filter fun t =>
    Bij (range f.keys.card) f.keys (cell t)

def stamps (f : Frame) : Finset Stamp :=
  (orders f).image fun t => stamp f (cell t)

theorem stamps_nonempty (l : f.keys.card ≤ 4) : (stamps f).Nonempty := by
  obtain ⟨k,b⟩ := Bij.index f.keys
  let I := range f.keys.card
  have t : tab I k ∈ orders f := by
    refine mem_filter.mpr ⟨mem_choices.mpr ⟨image_subset_iff.mpr ?_,?_⟩,?_⟩
    · exact fun i hi => mem_product.mpr ⟨range_mono l hi,b.mem hi⟩
    · exact card_image_le.trans ((card_range _).trans_le l)
    refine ⟨fun i hi => by rw [cell_tab k hi];exact b.mem hi,?_,?_⟩
    · intro i j hi hj e
      rw [cell_tab k hi,cell_tab k hj] at e
      exact b.inj hi hj e
    intro K hK
    obtain ⟨i,hi,rfl⟩ := b.onto hK
    exact ⟨i,hi,cell_tab _ hi⟩
  exact ⟨_,mem_image_of_mem _ t⟩

theorem Inside.bij (p : Parts V Q) (vis : far Q A = ∅) (h : Inside E L V V A Q f) :
    Bij f.keys Q (piece Q) := by
  rw [h.keys]
  have atKey (K) (k : K ∈ restrict Q A) : piece Q K ∈ Q ∧ piece Q K ∩ A = K := by
    obtain ⟨T,t,rfl⟩ := key_near k
    rw [p.piece_key t]
    exact ⟨(mem_near.mp t).1,rfl⟩
  refine ⟨fun K k => (atKey K k).1,?_,?_⟩
  · intro K D k d e
    rw [← (atKey _ k).2,e,(atKey _ d).2]
  intro T t
  rcases near_or_far t A with n|a
  · exact ⟨_,near_key n,p.piece_key n⟩
  simp [vis] at a

structure Shows (E L : Edges) (Q : Family) (d : Stamp) (a : ℕ → Vertices) : Prop where
  bij : Bij d.1 Q a
  tag : ∀ i ∈ d.1, cell d.2.1 i = labels L (a i)
  col : ∀ i ∈ d.1, ∀ j ∈ d.1, cell d.2.2 (i,j) = color E (a i) (a j)

variable {d : Stamp}

theorem Inside.shows (p : Parts V Q) (vis : far Q A = ∅) (h : Inside E L V V A Q f)
    (m : d ∈ stamps f) : ∃ a, Shows E L Q d a := by
  obtain ⟨t,tb,rfl⟩ := mem_image.mp m
  have e := (mem_filter.mp tb).2
  have addr (i) (hi : i ∈ range f.keys.card) : cell t i ∈ f.addr :=
    mem_insert_of_mem (e.mem hi)
  refine ⟨_,(h.bij p vis).comp e,?_,?_⟩
  · intro i hi
    exact (cell_tab (D := range f.keys.card) (fun j => f.tags (cell t j)) hi).trans
      (h.paint _ (addr _ hi))
  intro i hi j hj
  exact (cell_tab (a := (i,j)) (D := range f.keys.card ×ˢ range f.keys.card)
    (fun u => f.matrix (cell t u.1) (cell t u.2)) (mem_product.mpr ⟨hi,hj⟩)).trans
    (h.rect _ (addr _ hi) _ (addr _ hj))

theorem Shows.compare {a b : ℕ → Vertices} (s : Shows E L P d a) (t : Shows F G Q d b) :
    ∃ r, Bij P Q r ∧ (∀ X ∈ P, labels L X = labels G (r X)) ∧
      (∀ X ∈ P, ∀ Y ∈ P, color E X Y = color F (r X) (r Y)) := by
  obtain ⟨k,c,_,e⟩ := s.bij.inverse
  refine ⟨b ∘ k,t.bij.comp c,?_,?_⟩
  · intro X hX
    exact (congrArg (labels L) (e _ hX).symm).trans
      ((s.tag _ (c.mem hX)).symm.trans (t.tag _ (c.mem hX)))
  intro X hX Y hY
  have eq := (s.col _ (c.mem hX) _ (c.mem hY)).symm.trans (t.col _ (c.mem hX) _ (c.mem hY))
  rwa [e _ hX,e _ hY] at eq

def stampPool (U : Vertices) : Finset Stamp :=
  (range 4).powerset ×ˢ (range 4 ×ˢ U.powerset).powerset ×ˢ
    ((range 4 ×ˢ range 4) ×ˢ palette).powerset

theorem stamp_in_pool (p : Parts V Q) (vis : far Q A = ∅) (h : Inside E L V V A Q f)
    (k : Q.card ≤ 4) (m : d ∈ stamps f) (lu : labels L V ⊆ U) : d ∈ stampPool U := by
  obtain ⟨t,tb,rfl⟩ := mem_image.mp m
  have s := range_mono ((h.card_eq p vis).trans_le k)
  have e := (mem_filter.mp tb).2
  have addr (i) (hi : i ∈ range f.keys.card) : cell t i ∈ f.addr :=
    mem_insert_of_mem (e.mem hi)
  refine mem_product.mpr ⟨mem_powerset.mpr s,mem_product.mpr ⟨tab_sub s ?_,
    tab_sub (product_subset_product s s) ?_⟩⟩
  · intro i hi
    rw [h.paint _ (addr i hi)]
    exact mem_powerset.mpr ((labels_mono L (p.sub ((h.bij p vis).mem (e.mem hi)))).trans lu)
  intro w hw
  obtain ⟨l,r⟩ := mem_product.mp hw
  rw [h.rect _ (addr _ l) _ (addr _ r)]
  exact mem_powerset.mpr (color_sub E _ _)

end
end Lax715214Proofs
