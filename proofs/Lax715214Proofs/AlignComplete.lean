import Lax715214Proofs.AlignSound

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}
variable {H : History E V} {i j : ℕ} {F : Finset Trace}
    {c d : ℕ → Vertices → ℕ}

theorem Anchors.clean_at (a : Anchors H X A) (i : ℕ) : Clean E (H.part i) X A :=
  fun _ h _ k => a.clean _ h k

theorem Anchors.balance (p : Parts V Q) (sub : X ∪ Y ⊆ V) (m : Marked Q X A)
    (n : Marked Q Y B) (dis : Disjoint X Y) :
    (restrict Q (X ∪ Y)).card + (restrict Q A).card + (restrict Q B).card =
      (restrict Q X).card + (restrict Q Y).card + (restrict Q (A ∪ B)).card := by
  have eq := (marked_seam p sub dis m.sub n.sub).balance
  rwa [Marked.restore p sub m n dis,restrict_restrict _ subset_union_left,
    restrict_restrict _ subset_union_right] at eq

theorem spent_compatible (sub : X ∪ Y ⊆ V) (dis : Disjoint X Y)
    (a : Anchors H X A) (b : Anchors H Y B)
    {l r : ℕ} (u : l ≤ spent H X i) (v : r ≤ spent H Y i) :
    Compatible A B (restrict (H.part i) (A ∪ B)) (restrict (H.part (i+1)) (A ∪ B))
      l r (spent H (X ∪ Y) i) := by
  refine ⟨(H.refines (Nat.le_succ i)).restrict _,?_⟩
  rw [restrict_restrict _ subset_union_left,restrict_restrict _ subset_union_right,
    restrict_restrict _ subset_union_left,restrict_restrict _ subset_union_right]
  have first := Anchors.balance (H.parts i) sub (a.marked i) (b.marked i) dis
  have last := Anchors.balance (H.parts (i+1)) sub (a.marked (i+1)) (b.marked (i+1)) dis
  have := spent_eq H X i
  have := spent_eq H Y i
  have := spent_eq H (X ∪ Y) i
  omega

def logbook (H : History E V) (L : Edges) (X A : Vertices) (c : ℕ → Vertices → ℕ) (i j : ℕ) :=
  pathWord H X (script H L X A c) i j

@[simp] theorem logbook_frame (H : History E V) (L : Edges) (X A : Vertices)
    (c : ℕ → Vertices → ℕ) (i j : ℕ) :
    (logbook H L X A c i j).1 = record E L V X A (H.part (i+j)) (c (i+j)) :=
  pathWord_current _ _ _ _ _

theorem logbook_add (sub : X ∪ Y ⊆ V) (dis : Disjoint X Y)
    (a : Anchors H X A) (b : Anchors H Y B)
    (u : ∀ l ≤ j, logbook H L X A c i l ∈ F) (v : ∀ l ≤ j, logbook H L Y B d i l ∈ F)
    (w : ∀ l ≤ j, logbook H L (X ∪ Y) (A ∪ B) (pool A B c d) i l ∈ F) :
    (logbook H L X A c i j,logbook H L Y B d i j,
      logbook H L (X ∪ Y) (A ∪ B) (pool A B c d) i j) ∈ triples E V X Y A B (H.part i) F := by
  apply accessible_run (fun l => (logbook H L X A c i l,logbook H L Y B d i l,
    logbook H L (X ∪ Y) (A ∪ B) (pool A B c d) i l))
  · exact fun l le => mem_product.mpr ⟨u l le,mem_product.mpr ⟨v l le,w l le⟩⟩
  · intro l
    simp only [logbook_frame]
    exact record_add (H.parts _) sub dis (a.marked _) (b.marked _) (a.clean_at _) (b.clean_at _) _ _ _
  · exact ⟨rfl,rfl,rfl,a.marked i,b.marked i,rfl⟩
  intro l
  obtain ⟨x,hx,p⟩ := pathWord_read H X (script H L X A c) i l
  obtain ⟨y,hy,q⟩ := pathWord_read H Y (script H L Y B d) i l
  refine ⟨x,mem_range.mpr (Nat.lt_succ_of_le p.1),y,mem_range.mpr (Nat.lt_succ_of_le q.1),
    spent H (X ∪ Y) (i+l),mem_range.mpr (Nat.lt_succ_of_le (spent_le _ _ _)),p,q,
    pathWord_write H (X ∪ Y) (script H L (X ∪ Y) (A ∪ B) (pool A B c d)) i l,?_⟩
  simp only [logbook_frame]
  exact spent_compatible sub dis a b hx hy

theorem logbook_hide (xv : X ⊆ V) (ax : A ⊆ X) (ba : B ⊆ A)
    (b : Anchors H X B) (z : ∀ j, Credit E (H.part j) X A (c j))
    (u : ∀ l ≤ j, logbook H L X A c i l ∈ F)
    (v : ∀ l ≤ j, logbook H L X B (defaultCredit H X B) i l ∈ F) :
    (logbook H L X A c i j,logbook H L X B (defaultCredit H X B) i j) ∈ hiddenPairs E B F := by
  apply accessible_run (fun l => (logbook H L X A c i l,logbook H L X B (defaultCredit H X B) i l))
  · exact fun l le => mem_product.mpr ⟨u l le,v l le⟩
  · intro l
    simp only [logbook_frame]
    exact record_hide (z _) (H.parts _) xv (b.marked _) ax ba (b.clean_at _) L
  · exact ⟨rfl,rfl⟩
  intro l
  obtain ⟨x,hx,p⟩ := pathWord_read H X (script H L X A c) i l
  exact ⟨x,mem_range.mpr (Nat.lt_succ_of_le p.1),spent H X (i+l),
    mem_range.mpr (Nat.lt_succ_of_le (spent_le _ _ _)),p,
    pathWord_write H X (script H L X B (defaultCredit H X B)) i l,hx⟩

end
end Lax715214Proofs
