import Lax715214Proofs.CanFrame

/-! A finite alphabet for fixed anchors at a cut. It also contains
inconsistent frames, which the transition tests are allowed to reject. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

def palette : Family := ({0,1} : Vertices).powerset

def rawFrames (D I O T : Family) : Finset Frame.Raw :=
  (D.powerset ×ˢ (D ×ˢ I).powerset ×ˢ (D ×ˢ O).powerset ×ˢ (D ×ˢ T).powerset) ×ˢ
  ((D ×ˢ D) ×ˢ palette).powerset ×ˢ (D ×ˢ palette).powerset ×ˢ I ×ˢ O

def alphabet (E L : Edges) (V X A : Vertices) : Finset Frame :=
  (rawFrames A.powerset (masks E X (V \ X)) (masks E (V \ X) X)
    (labels L V).powerset).image Frame.ofRaw

theorem tab_sub {α : Type} [DecidableEq α] {F G : Finset α} (d : F ⊆ G)
    {f : α → Vertices} {Y : Family} (h : ∀ a ∈ F, f a ∈ Y) :
    tab F f ∈ (G ×ˢ Y).powerset := by
  apply mem_powerset.mpr
  intro t ht
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
  exact mem_product.mpr ⟨d ha,h _ ha⟩

theorem key_space (Q : Family) (A : Vertices) :
    insert ∅ (restrict Q A) ⊆ A.powerset := by
  intro K h
  rcases mem_insert.mp h with rfl|a
  · exact mem_powerset.mpr (empty_subset _)
  obtain ⟨_,_,_,rfl⟩ := mem_restrict.mp a
  exact mem_powerset.mpr inter_subset_right

theorem colors_two (n : ℕ) (h : n ≤ 2) : range n ∈ palette := by
  apply mem_powerset.mpr
  intro i hi
  simp only [mem_insert,mem_singleton]
  have := mem_range.mp hi
  omega

theorem record_mem {c : Vertices → ℕ} (p : Parts V Q) (m : Marked Q X A)
    (a : Credit E Q X A c) (L : Edges) :
    record E L V X A Q c ∈ alphabet E L V X A := by
  let f := record E L V X A Q c
  have d := key_space Q A
  have s (K) (k : K ∈ insert ∅ (restrict Q A)) : piece Q K ⊆ V :=
    piece_sub p (f := f) rfl k
  apply mem_image.mpr
  refine ⟨f.raw,?_,rfl⟩
  simp only [f,Frame.raw,record,rawFrames,mem_product]
  refine ⟨⟨mem_powerset.mpr ((subset_insert _ _).trans d),tab_sub d (fun _ _ =>
    mask_mem _ _ inter_subset_right),tab_sub d (fun K k =>
      mask_mem _ _ (sdiff_subset_sdiff (s K k) Subset.rfl)),tab_sub d (fun K k =>
        mem_powerset.mpr (labels_mono _ (inter_subset_left.trans (s K k))))⟩,?_,?_,
    mask_mem _ _ m.flat,mask_mem _ _ (flat_far p X)⟩
  · exact tab_sub (product_subset_product d d) (fun _ _ => mem_powerset.mpr (color_sub _ _ _))
  exact tab_sub d (fun K k => colors_two _ (a.limit k))

variable {α β J : Type} {C : Context J} {s : J → Finset α} {t : J → Finset β}
    {e l : J → Edges} {v u z a : J → Vertices} {b : J → ℕ}

theorem Small.image [DecidableEq β] {f : J → α → β} (k : Small C (fun i => (s i).card)) :
    Small C (fun i => ((s i).image (f i)).card) :=
  k.of_le (fun _ => card_image_le)

theorem Small.powerset (k : Small C (fun i => (s i).card)) :
    Small C (fun i => (s i).powerset.card) :=
  ((Small.lit C 2).pow k).of_le fun _ => (card_powerset _).le

theorem Small.product (k : Small C (fun i => (s i).card)) (h : Small C (fun i => (t i).card)) :
    Small C (fun i => (s i ×ˢ t i).card) :=
  (k.mul h).of_le fun _ => (card_product _ _).le

theorem Small.hoods (sh : ∀ i, Covered (e i) (v i) (b i) (u i)) (k : Small C b) :
    Small C (fun i => ((u i).image (hood (e i) (v i \ u i))).card) := by
  refine (k.add ((Small.lit C 2).pow k)).of_le fun i => ?_
  obtain ⟨xv,W,c,w⟩ := sh i
  exact (small_hoods xv w).trans (Nat.add_le_add c (Nat.pow_le_pow_right (by decide) c))

theorem Small.outHoods (sh : ∀ i, Covered (e i) (v i) (b i) (u i)) (k : Small C b) :
    Small C (fun i => ((v i \ u i).image (hood (e i) (u i))).card) := by
  have h := hoods (fun i => (sh i).out) k
  have eq (i : J) : v i \ (v i \ u i) = u i := by
    ext x; have a := (sh i).1; simp only [mem_sdiff];exact ⟨by tauto,fun l => ⟨a l,by tauto⟩⟩
  simp only [eq] at h; exact h

theorem Can.getMasks (ce : Can C e) (cu : Can C u) (cz : Can C z)
    (k : Small C (fun i => ((u i).image (hood (e i) (z i))).card)) :
    Can C (fun i => masks (e i) (u i) (z i)) := by
  unfold masks; fpt [Can.getExpand,Can.getHood]

variable {ds iset os ts : J → Family}

theorem Can.getPalette (C : Context J) : Can C (fun _ => palette) := by
  unfold palette
  apply Can.powerset _ (Small.lit _ _)
  fpt

theorem Can.getRawFrames (cd : Can C ds) (ci : Can C iset) (co : Can C os) (ct : Can C ts)
    (kd : Small C (fun i => (ds i).card)) (ki : Small C (fun i => (iset i).card))
    (ko : Small C (fun i => (os i).card)) (kt : Small C (fun i => (ts i).card)) :
    Can C (fun i => rawFrames (ds i) (iset i) (os i) (ts i)) := by
  have cp := Can.getPalette C
  have kp := Small.lit C palette.card
  unfold rawFrames
  fpt [Small.product]

theorem Small.rawFramesCard
    (kd : Small C (fun i => (ds i).card)) (ki : Small C (fun i => (iset i).card))
    (ko : Small C (fun i => (os i).card)) (kt : Small C (fun i => (ts i).card)) :
    Small C (fun i => (rawFrames (ds i) (iset i) (os i) (ts i)).card) := by
  have kp := Small.lit C palette.card
  unfold rawFrames
  fpt [Small.product,Small.powerset]

theorem Can.getAlphabet (ce : Can C e) (cl : Can C l) (cv : Can C v) (cu : Can C u)
    (ca : Can C a) (sh : ∀ i, Covered (e i) (v i) (b i) (u i)) (k : Small C b)
    (ka : Small C (fun i => (a i).card)) (kt : Small C (fun i => (labels (l i) (v i)).card)) :
    Can C (fun i => alphabet (e i) (l i) (v i) (u i) (a i)) := by
  have ki := Small.hoods sh k
  have ko := Small.outHoods sh k
  have r := Can.getRawFrames (ca.powerset ka)
    (ce.getMasks cu (cv.sdiff cu) ki) (ce.getMasks (cv.sdiff cu) cu ko)
    ((cl.getLabels cv).powerset kt) ka.powerset ki.powerset.image ko.powerset.image kt.powerset
  exact r.image (f := fun _ => Frame.ofRaw) (r.member.view fun _ => rfl)

theorem Small.alphabetCard (sh : ∀ i, Covered (e i) (v i) (b i) (u i)) (k : Small C b)
    (ka : Small C (fun i => (a i).card)) (kt : Small C (fun i => (labels (l i) (v i)).card)) :
    Small C (fun i => (alphabet (e i) (l i) (v i) (u i) (a i)).card) := by
  unfold alphabet masks
  apply Small.image
  exact Small.rawFramesCard ka.powerset (Small.hoods sh k).powerset.image
    (Small.outHoods sh k).powerset.image kt.powerset

end
end Lax715214Proofs
