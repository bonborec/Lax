import Lax715214Proofs.Building

/-! Gathering the traces of the children and reading the output at the root. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}
variable {H : History E V} {bags F : Family} {i j : ℕ}

theorem Parts.flat_eq (p : Parts V F) : flat F = V := by
  apply Subset.antisymm (flat_sub p (Subset.refl _))
  exact fun _ h => mem_flat.mpr (p.cover h)

theorem Parts.nonempty (p : Parts V F) (ne : V.Nonempty) : F.Nonempty := by
  obtain ⟨_,h⟩ := ne
  obtain ⟨_,t,_⟩ := p.cover h
  exact ⟨_,t⟩

theorem gather (uv : U ⊆ V) (p : Parts X F) (D : Family) (df : D ⊆ F) (ne : D.Nonempty)
    (le : D.card ≤ 5)
    (h : ∀ T ∈ F, T ∈ cuts E V U bags ∧
      ReadyAt H L (sides E V U bags) (5 * shieldSize V U bags) i j T) :
    ∃ A c, Built H L (sides E V U bags) (5 * shieldSize V U bags) i j
      (flat D) A c D.card := by
  induction D using Finset.induction_on with
  | empty => simp at ne
  | @insert T D td ih =>
    obtain ⟨tf,sub⟩ := insert_subset_iff.mp df
    obtain ⟨A,u⟩ := (h T tf).2
    rcases D.eq_empty_or_nonempty with rfl|e
    · simpa [flat] using (show ∃ A c, Built H L (sides E V U bags)
        (5 * shieldSize V U bags) i j T A c 1 from ⟨_,_,u⟩)
    have side := side_of_sub (fun S s => (h S (df s)).1) le
    rw [card_insert_of_notMem td] at le ⊢
    obtain ⟨B,c,v⟩ := ih sub e (by omega)
    have dis : Disjoint (flat D) T := by
      apply disjoint_left.mpr
      intro x a b
      obtain ⟨S,s,xs⟩ := mem_flat.mp a
      exact td (p.unique (sub s) tf xs b ▸ s)
    rw [show flat (insert T D) = flat D ∪ T by simp [flat,union_comm]] at side ⊢
    exact ⟨_,_,v.add u (card_pos.mpr e) le_rfl le dis side (sides_covered uv side)⟩

theorem History.ready (H : History E V) (full : H.Full) (hit : Hits E U bags) (uv : U ⊆ V)
    (ne : V.Nonempty) (L : Edges) (i j : ℕ) :
    ReadyAt H L (sides E V U bags) (5 * shieldSize V U bags) i j V := by
  refine H.hierarchy full hit uv (fun X => X.Nonempty →
    ReadyAt H L (sides E V U bags) (5 * shieldSize V U bags) i j X) ?_ ?_ ne ne
  · intro x a s _
    exact ReadyAt.single (cut_side a) (card_singleton _) s (sides_covered uv (cut_side a)) L i j
  intro X a s F p le h nx
  obtain ⟨A,c,u⟩ := gather uv p F (Subset.refl _) (p.nonempty nx) le
    (fun T t => ⟨(h T t).1,(h T t).2 (p.ne t)⟩)
  rw [p.flat_eq] at u
  exact u.thin le s (sides_covered uv (cut_side a))

def solve (E L : Edges) (V U : Vertices) (bags P : Family) : Finset Frame :=
  output E L V P (dpSpace E L V (sides E V U bags) (5 * shieldSize V U bags))

theorem solve_sound (p : Parts V P) (uv : U ⊆ V) (m : f ∈ solve E L V U bags P) :
    ∃ Q, Reach E P Q ∧ Q.card ≤ 4 ∧
      ∃ A ⊆ V, far Q A = ∅ ∧ Inside E L V V A Q f :=
  output_sound p (fun _ x => (sides_covered uv x).1) m

theorem solve_complete (hit : Hits E U bags) (uv : U ⊆ V) (ne : V.Nonempty)
    (init : Reach E (singles V) P) (z : Reach E P Q) (le : Q.card ≤ 4) (L : Edges) :
    ∃ f ∈ solve E L V U bags P, ∃ A ⊆ V, far Q A = ∅ ∧ Inside E L V V A Q f := by
  obtain ⟨H,i,t,full,it,_,rfl,rfl⟩ := init.complete z le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le it
  obtain ⟨A,u⟩ := H.ready full hit uv ne L i j
  have p := H.parts (i+j)
  have hiddenEnd : hidden (H.part (i+j)) V A = ∅ := by
    by_contra hn
    have := u.anchors.many _ (nonempty_iff_ne_empty.mpr hn)
    rw [p.restrict_self] at this
    omega
  have done := record_done V le hiddenEnd E L (defaultCredit H V A (i+j))
  have vis : far (H.part (i+j)) A = ∅ := by
    simpa [hidden,p.near_all] using hiddenEnd
  have inside := record_inside E L p (Subset.refl _) (u.anchors.marked (i+j))
    (defaultCredit H V A (i+j))
  rw [p.restrict_self] at inside
  refine ⟨_,mem_image.mpr ⟨_,mem_filter.mpr ⟨u.entry,rfl,?_,?_⟩,logbook_frame _ _ _ _ _ _ _⟩,
    A,u.anchors.sub,vis,inside⟩
  · apply pathWord_all
    exact fun l _ => record_root (H.parts _) u.anchors.sub L (u.credits _)
  · simpa only [logbook_frame] using done

end
end Lax715214Proofs
