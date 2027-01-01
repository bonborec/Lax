import Lax715214Proofs.Cuts

namespace Lax715214Proofs
open Finset Classical Lax528502
noncomputable section

/-- U is the core. The other vertices (e.g. those used for stationary
pins) can be placed freely. -/
def cutsAt (E : Edges) (V T : Vertices) : Family :=
  ((V \ T).powerset ×ˢ (comps E T).powerset).image fun p => p.1 ∪ flat p.2

def cuts (E : Edges) (V U : Vertices) (bags : Family) :=
  (choices 4 bags).biUnion fun W => cutsAt E V (U \ flat W)

/-- Include intermediate nodes of binary refinements of arity-five nodes. -/
def sides (E : Edges) (V U : Vertices) (bags : Family) :=
  (choices 5 (cuts E V U bags)).image flat

def shieldSize (V U : Vertices) (bags : Family) :=
  (V \ U).card + 4 * cap bags

variable {E : Edges} {V U X T Z : Vertices} {bags W : Family} {q : ℕ}

theorem shield_iff (tv : T ⊆ V) : X ∈ cutsAt E V T ↔ X ⊆ V ∧ Shield E T X ∅ := by
  constructor
  · intro h
    obtain ⟨⟨Y,F⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hf⟩ := mem_product.mp hp
    have y : Y ⊆ V \ T := mem_powerset.mp hy
    have f : F ⊆ comps E T := mem_powerset.mp hf
    refine ⟨union_subset (y.trans sdiff_subset) ?_,?_⟩
    · intro x hx
      obtain ⟨D,hd,hx⟩ := mem_flat.mp hx
      exact tv ((comps_parts _ _).sub (f hd) hx)
    · intro x xt hx z zt nz e
      exfalso
      rcases mem_union.mp hx with hx|hx
      · exact (mem_sdiff.mp (y hx)).2 xt
      obtain ⟨D,hd,hx⟩ := mem_flat.mp hx
      exact nz (mem_union_right _ (mem_flat.mpr ⟨_,hd,comp_step (f hd) hx zt e⟩))
  · rintro ⟨xv,c⟩
    let F := (comps E T).filter (· ⊆ X)
    refine mem_image.mpr ⟨(X \ T,F),mem_product.mpr ⟨mem_powerset.mpr
      (sdiff_subset_sdiff xv Subset.rfl),mem_powerset.mpr (filter_subset _ _)⟩,?_⟩
    change X \ T ∪ flat F = X
    apply Subset.antisymm
    · apply union_subset sdiff_subset
      intro x hx
      obtain ⟨D,hd,hx⟩ := mem_flat.mp hx
      exact (mem_filter.mp hd).2 hx
    · intro x hx
      by_cases xt : x ∈ T
      · obtain ⟨D,hd,xd⟩ := (comps_parts E T).cover xt
        have dt := (comps_parts E T).sub hd
        have dx : D ⊆ X := by
          apply (comp_conn hd).closed xd hx
          intro u hu v hv e ux
          by_contra nv
          simpa using c _ (dt hu) ux _ (dt hv) nv e
        exact mem_union_right _ (mem_flat.mpr ⟨D,mem_filter.mpr ⟨hd,dx⟩,xd⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,xt⟩)

theorem cuts_chain (hit : Hits E U bags) (uv : U ⊆ V) {X : Finset (↥V)}
    (C : ChainCuts.Cover (graphOn E V) X 4) :
    X.map (subNumber V) ∈ cuts E V U bags := by
  obtain ⟨W,hw,c⟩ := chain_shield hit uv C
  refine mem_biUnion.mpr ⟨W,hw,(shield_iff (sdiff_subset.trans uv)).mpr ⟨?_,?_⟩⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_map.mp hx
    exact a.property
  · intro x hx h y hy n e
    obtain ⟨xu,nx⟩ := mem_sdiff.mp hx
    obtain ⟨yu,ny⟩ := mem_sdiff.mp hy
    exact False.elim ((c _ xu h _ yu n e).elim nx ny)

theorem small_shield (V U : Vertices) (hw : W ∈ choices 4 bags) :
    (V \ (U \ flat W)).card ≤ shieldSize V U bags := by
  have sub : V \ (U \ flat W) ⊆ (V \ U) ∪ flat W := by
    intro x hx
    simp only [mem_sdiff,mem_union] at *
    tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (flat_card hw) _))

theorem cuts_covered (uv : U ⊆ V) (hx : X ∈ cuts E V U bags) :
    Covered E V (shieldSize V U bags) X := by
  obtain ⟨W,hw,h⟩ := mem_biUnion.mp hx
  obtain ⟨sub,sh⟩ := (shield_iff (sdiff_subset.trans uv)).mp h
  refine ⟨sub,_,small_shield V U hw,?_⟩
  intro x xv hx y yv hy e
  by_cases a : x ∈ U \ flat W
  · by_cases b : y ∈ U \ flat W
    · simpa using sh _ a hx _ b hy e
    exact .inr (mem_sdiff.mpr ⟨yv,b⟩)
  exact .inl (mem_sdiff.mpr ⟨xv,a⟩)

theorem sides_covered (uv : U ⊆ V) (hx : X ∈ sides E V U bags) :
    Covered E V (5 * shieldSize V U bags) X := by
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hx
  obtain ⟨le,k⟩ := mem_choices.mp hF
  exact Covered.unions (fun _ h => cuts_covered uv (le h)) k

theorem side_of_sub {F : Family} (le : F ⊆ cuts E V U bags) (k : F.card ≤ 5) :
    flat F ∈ sides E V U bags :=
  mem_image_of_mem _ (mem_choices.mpr ⟨le,k⟩)

theorem cut_side (h : X ∈ cuts E V U bags) : X ∈ sides E V U bags := by
  simpa [flat] using side_of_sub (singleton_subset_iff.mpr h) (by simp)

variable {I : Type} {C : Context I} {e : I → Edges} {v u t : I → Vertices}
    {f : I → Family} {n : I → ℕ}

theorem Can.cutsAt (a : Can C e) (b : Can C v) (c : Can C t)
    (k : Small C (fun i => (v i \ t i).card))
    (l : Small C (fun i => (Lax715214Proofs.comps (e i) (t i)).card)) :
    Can C (fun i => cutsAt (e i) (v i) (t i)) := by
  unfold Lax715214Proofs.cutsAt
  fpt [Can.comps,Can.flat]

theorem Small.shieldSize (h : Small C (fun i => (v i \ u i).card))
    (b : Small C (fun i => cap (f i))) :
    Small C (fun i => shieldSize (v i) (u i) (f i)) :=
  h.add ((Small.lit _ 4).mul b)

theorem Can.cuts (a : Can C e) (b : Can C v) (c : Can C u) (g : Can C f)
    (k : Small C (fun i => shieldSize (v i) (u i) (f i))) (l : Small C n)
    (h : ∀ i, Few (e i) (u i) (f i) (n i)) :
    Can C (fun i => cuts (e i) (v i) (u i) (f i)) := by
  unfold Lax715214Proofs.cuts
  apply Can.biUnion (g.choices 4)
  apply Can.cutsAt (a.lift _) (b.lift _)
  · fpt [Can.flat]
  · exact (k.lift _).of_le fun j => small_shield _ _ j.2.property
  · exact (l.lift _).of_le fun j => h j.1 _ j.2.property

theorem Can.sides (a : Can C (fun i => Lax715214Proofs.cuts (e i) (v i) (u i) (f i))) :
    Can C (fun i => sides (e i) (v i) (u i) (f i)) :=
  (a.choices 5).image (f := fun _ => Lax715214Proofs.flat) (a.choices 5).member.flat

end
end Lax715214Proofs
