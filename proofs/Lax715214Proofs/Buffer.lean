import Lax715214Proofs.Busy

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

theorem singleton_parts (a : A.Nonempty) : Parts A {A} :=
  ⟨fun m => mem_singleton.mp m ▸ a,fun m => mem_singleton.mp m ▸ Subset.refl _,
    fun m => ⟨_,mem_singleton_self _,m⟩,
    fun {_ _} x y {_} _ _ => (mem_singleton.mp x).trans (mem_singleton.mp y).symm⟩

theorem single_legal (l : 1 ≤ k) : Legal E {B} k {A} := by
  constructor
  · intro X _
    apply (card_le_card (filter_subset _ _)).trans
    simpa using (card_union_le ({A} : Family) {B})
  intro X _
  exact ((card_le_card (filter_subset _ _)).trans (card_singleton A).le).trans l

theorem Interval.play {G : ℕ → Vertices} (h : Interval H W B G i j k) (dv : D ⊆ V)
    (dis : Disjoint D (G i)) (l : D ⊆ G j) (link : ¬ Link E D (G i)) :
    Play E {B} k (singles D ∪ {G i}) {D ∪ G i} := by
  have p := H.prepare dv (R := {B}) (i := i) (fun X x m _ r => mem_singleton.mp r ▸ h.clean dis l x m)
  have st := prep_buffers H dv (singleton_subset_iff.mpr (h.follows.1 i))
    (M := {G i}) (by simpa [flat] using dis)
    (fun _ m => mem_singleton.mp m ▸ link) p (single_legal (by have := h.cost;omega) : Legal E {B} k {G i})
  rw [zero_add] at st
  have h₁ : D ∪ flat {G i} ⊆ G j := by
    simpa [flat] using union_subset l (h.follows.2 h.le)
  have ne : (D ∪ flat {G i}).Nonempty := by
    simpa [flat] using ((H.parts i).ne (h.follows.1 i)).mono (subset_union_right : G i ⊆ D ∪ G i)
  have h₂ := st.trans (H.walk h.le (fun _ a b => h.legal h₁ a b))
  rw [restrict_all (H.parts j) (h.follows.1 j) h₁ ne] at h₂
  simpa only [show flat {G i} = G i by simp [flat]] using h₂

theorem singleton_bij (f : Vertices → Vertices) (h : f A = X) : Bij {A} {X} f :=
  ⟨fun _ a => mem_singleton.mpr ((congrArg f (mem_singleton.mp a)).trans h),
    fun _ _ a b _ => (mem_singleton.mp a).trans (mem_singleton.mp b).symm,
    fun _ x => ⟨_,mem_singleton_self _,h.trans (mem_singleton.mp x).symm⟩⟩

theorem Play.change_buffer (z : Play E {B} k (singles D ∪ {A}) {D ∪ A})
    (a : A.Nonempty) (x : X.Nonempty) (b : B.Nonempty)
    (d : Disjoint D A) (e : Disjoint D X) (p : Disjoint B (D ∪ A))
    (l : ¬ Link E D A) (m : ¬ Link E D X)
    (fit : color E X B ⊆ color E A B) :
    Play E {B} k (singles D ∪ {X}) {D ∪ X} := by
  have old := (singles_parts D).union (singleton_parts a) d
  have new := (singles_parts D).union (singleton_parts x) e
  have c : CopyOf E E D {A} {X} {B} {B} (fun _ => X) id := by
    refine ⟨(singles_parts _).apart (singleton_parts a) d,
      (singles_parts _).apart (singleton_parts x) e,singleton_bij _ rfl,Bij.id _,
      fun _ _ _ _ => Iff.rfl,?_,?_,fun _ _ _ _ => Subset.refl _,?_⟩
    · intro Z h Y y
      obtain rfl := mem_singleton.mp y
      have q := singles_parts D
      rw [no_link_color (q.ne h) x (fun r => m (r.mono (q.sub h) (Subset.refl _))),
        no_link_color (q.ne h) a (fun r => l (r.mono (q.sub h) (Subset.refl _)))]
    · intro Y y Z v n
      exact (n ((mem_singleton.mp y).trans (mem_singleton.mp v).symm)).elim
    intro Y y Z v
    rw [mem_singleton.mp y,mem_singleton.mp v]
    exact fit
  have u := c.compare.play old new (by
    intro Y y sub
    obtain rfl := mem_singleton.mp y
    obtain ⟨_,v⟩ := b
    exact disjoint_left.mp p v (sub v)) z
  have card := (exchange_parts old new c.compare.mobile.bij (z.parts old) z.refines).2.card
  rw [card_singleton] at card
  rwa [(u.parts new).one (x.mono subset_union_right) card.ge] at u

end
end Lax715214Proofs
