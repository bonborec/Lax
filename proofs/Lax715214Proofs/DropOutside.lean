import Lax715214Proofs.Drop

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

/-- Dropped slots have no attachment. Their relation to each exterior
vertex must be uniform. -/
def Release (E : Edges) (B : Vertices) (f g : Frame) :=
  f.away = g.away ∧ f.outside ∅ = ∅ ∧
  (∀ K ∈ g.keys, f.outside (piece f.keys K) = g.outside K) ∧
  ∀ K ∈ far f.keys B, f.outside K = ∅ ∧ ∀ z ∈ g.away, ¬ Red E (f.inside K) {z}

theorem Release.outside (a : Release E B f g) (p : Parts V Q)
    (xv : X ⊆ V) (m : Marked Q X B) (ax : A ⊆ X) (ba : B ⊆ A)
    (v : View E L V X A Q f) (w : View E L V X B Q g)
    (o : Outside E V X Q g) : Outside E V X Q f := by
  obtain ⟨eq,z,fresh,gone⟩ := a
  refine ⟨fun K k => ?_,eq.trans o.away⟩
  rcases mem_insert.mp k with rfl|k
  · simp [z]
  obtain ⟨T,t,rfl⟩ := key_near (v.keys ▸ k : K ∈ restrict Q A)
  rw [p.piece_key t]
  rcases near_or_hidden t B with y|u
  · have b := addr_key w.keys y
    have e := fresh _ (w.keys.symm ▸ near_key y)
    rw [keys_above p (ax.trans xv) v.keys ba y,o.outer _ b,p.piece_key y] at e
    exact e
  rw [(gone _ (dropped_key v.keys u)).1,sdiff_eq_empty_iff_subset.mpr (m.pure (drop_sub ax ba u)),
    mask_empty]

theorem Release.uniform (a : Release E B f g) (p : Parts V Q)
    (m : Marked Q X B) (ax : A ⊆ X) (ba : B ⊆ A) (v : View E L V X A Q f)
    (o : Outside E V X Q g) (t : T ∈ hidden Q A B) (hx : x ∈ flat (far Q X)) :
    ¬Red E T {x} := by
  have n := (mem_far.mp t).1
  have k := a.2.2.2 _ (dropped_key v.keys t)
  have xt : x ∈ g.away := by rw [o.away];exact mask_sub _ _ (flat_far p _) hx
  have h := k.2 _ xt
  have tx := m.pure (drop_sub ax ba t)
  rw [v.core _ (addr_key v.keys n),p.piece_key n,inter_eq_left.mpr tx] at h
  exact fun e => h (e.mono (mask_sub _ _ tx) Subset.rfl)

theorem release (p : Parts V Q) (xv : X ⊆ V) (m : Marked Q X B) (ax : A ⊆ X) (ba : B ⊆ A)
    (v : View E L V X A Q f) (w : View E L V X B Q g)
    (o : Outside E V X Q f) (u : Outside E V X Q g) (c : Clean E Q X B) :
    Release E B f g := by
  refine ⟨o.away.trans u.away.symm,by rw [o.outer _ (addr_empty _)];simp,?_,?_⟩
  · intro K k
    have eq : g.keys = restrict f.keys B := by rw [w.keys,v.keys,restrict_restrict _ ba]
    obtain ⟨r,l⟩ := drop_piece p (ax.trans xv) v.keys eq ba (addr_of_key k)
    rw [o.outer _ r,l,u.outer _ (addr_of_key k)]
  intro K k
  have z := drop_sub ax ba (key_dropped p v.keys ba k)
  have t := m.pure z
  have a := addr_of_key (mem_far.mp k).1
  refine ⟨by rw [o.outer _ a,sdiff_eq_empty_iff_subset.mpr t,mask_empty],?_⟩
  intro x hx
  rw [u.away] at hx
  obtain ⟨xt,y,hy,e⟩ := mem_mask.mp hx
  obtain ⟨D,d,yd⟩ := mem_flat.mp hy
  rw [v.core _ a,inter_eq_left.mpr t,red_mask_left t (singleton_subset_iff.mpr xt),
    red_comm,← red_mask_vertex t e]
  exact fun r => c _ z _ d (r.symm.mono Subset.rfl (singleton_subset_iff.mpr yd))

end
end Lax715214Proofs
