import Lax715214Proofs.Modules

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y A B S J D T : Vertices} {bags : Family}

theorem accept_separate (a : Accept E X) (b : Accept E Y) (d : Disjoint X Y)
    (h : ∀ x ∈ X, ∀ y ∈ Y, ¬ Adj E x y) : Accept E (X ∪ Y) := by
  obtain ⟨P,z,k⟩ := a
  obtain ⟨Q,t,l⟩ := b
  have p := z.parts (singles_parts X)
  have q := t.parts (singles_parts Y)
  have c : Clear E P Q := by
    intro A u B v m
    obtain ⟨x,hx,y,hy,e⟩ := (red_iff.mp m).2
    exact h _ (p.sub u hx) _ (q.sub v hy) e
  have run := z.parallel (singles_parts X) (singles_parts Y) d t c
  rw [← singles_union] at run
  obtain ⟨R,w,m⟩ := finish_small (p.union q d) run.last ((card_union_le _ _).trans (by omega))
  exact ⟨_,run.trans w,m⟩

theorem uniform_module (h : (supports E S X).card ≤ 1) (l : nbhd E V X ⊆ S) :
    Modular E V X := by
  intro y u r
  obtain ⟨⟨a,m,b,n,f⟩,⟨c,w,d,k,g⟩⟩ := red_iff.mp r
  obtain rfl := mem_singleton.mp n
  obtain rfl := mem_singleton.mp k
  have s := l (mem_nbhd.mpr ⟨(mem_sdiff.mp u).1,(mem_sdiff.mp u).2,c,w,g.symm⟩)
  have eq := card_le_one.mp h _ (mem_image_of_mem _ m) _ (mem_image_of_mem _ w)
  have t : _ ∈ hood E S c := mem_filter.mpr ⟨s,g⟩
  rw [← eq] at t
  exact f (mem_filter.mp t).2

theorem insert_uniform (hit : Hits E V bags) (dj : Disjoint V J)
    (d : D ∈ comps E (V \ S)) (t : T ∈ comps E (V \ S)) (ne : D ≠ T)
    (eq : profile E S J D bags = profile E S J T bags)
    (single : (supports E S T).card ≤ 1) (old : Accept E (V \ T)) : Accept E V := by
  have p := comps_parts E (V \ S)
  have dis := p.disj d t ne
  have dv := (p.sub d).trans (sdiff_subset (s := V))
  have tv := (p.sub t).trans (sdiff_subset (s := V))
  have a := old.project (diff_sub dv dis)
  have b := isolated_accept eq (hit.mono dv) (p.ne d) (dj.mono_left dv) (dj.mono_left tv) a
  have both := accept_separate a b dis (by
    intro x hx y hy e
    exact disjoint_right.mp dis hy (comp_step d hx (p.sub t hy) e))
  have same : supports E S D = supports E S T := congrArg Prod.fst eq
  have size : (supports E S (D ∪ T)).card ≤ 1 := by
    unfold supports at *
    rwa [image_union,same,union_idempotent]
  have sub : nbhd E V (D ∪ T) ⊆ S := by
    intro y m
    obtain ⟨v,n,x,hx,e⟩ := mem_nbhd.mp m
    rcases mem_union.mp hx with u|u
    · exact comp_nbhd d (mem_nbhd.mpr ⟨v,fun k => n (mem_union_left _ k),_,u,e⟩)
    exact comp_nbhd t (mem_nbhd.mpr ⟨v,fun k => n (mem_union_right _ k),_,u,e⟩)
  obtain ⟨x,hx⟩ := p.ne d
  apply (uniform_module size sub).accept (union_subset dv tv) (mem_union_left _ hx) both
  apply old.project
  exact insert_subset (mem_sdiff.mpr ⟨dv hx,disjoint_left.mp dis hx⟩)
    (sdiff_subset_sdiff (Subset.refl _) subset_union_right)

end
end Lax715214Proofs
