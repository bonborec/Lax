import Lax715214Proofs.Rows

/-! At a partial state there is a single varying boundary part.
Up to that state every constant row is complete to the collector. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S : Vertices} {P Q L K : Family}
    {x y : ℕ}

theorem pinned_of_row (p : Parts V P) (_c : Calm E S C P) (sv : S ⊆ V)
    (a : A ∈ P) (br : Broad E (V \ S) A) (ca : C ⊆ A)
    (s : x ∈ varying E S C) : Pinned E (V \ S) P A (block P x) := by
  obtain ⟨sx,r⟩ := mem_varying.mp s
  have v := sv sx
  have n : ¬ block P x ⊆ V \ S := fun k => (mem_sdiff.mp (k (p.mem v))).2 sx
  exact ⟨a,br,mem_redSet.mpr ⟨p.has v,fun e => n (e.symm ▸ br.1),
    r.mono ca (singleton_subset_iff.mpr (p.mem v))⟩,n⟩

theorem fixed_at_partial (p : Parts V P) (w : Width E P) (c : Calm E S C P)
    (sv : S ⊆ V) (a : A ∈ P) (br : Broad E (V \ S) A) (ca : C ⊆ A)
    (s : x ∈ varying E S C) (d : D ∈ comps E (V \ S)) (m : Partial D A) :
    varying E S C ∈ P ∧ ∀ y ∈ S, y ∉ varying E S C → ¬ Red E A {y} := by
  have h := pinned_of_row p c sv a br ca s
  obtain ⟨B,b,ne,bw,l⟩ := h.exit p sdiff_subset (c.separated p) d m
  have rb := mem_redSet.mpr ⟨b,ne,br.red bw l.link⟩
  have same (y) (u : y ∈ S) (r : Red E A {y}) : y ∈ block P x := by
    have yy := p.mem (sv u)
    have out : ¬ block P y ⊆ V \ S := fun k => (mem_sdiff.mp (k yy)).2 u
    have e := mem_redSet.mpr ⟨p.has (sv u),show block P y ≠ A from
      fun eq => out (eq.symm ▸ br.1),r.mono (Subset.refl _) (singleton_subset_iff.mpr yy)⟩
    have eq := (w.two a h.pin rb (fun k => h.out (k.symm ▸ bw)) e).resolve_right
      (fun k => out (k.symm ▸ bw))
    exact eq ▸ yy
  have sub := c.varying_block (p.has (sv (varying_sub _ _ _ s))) (p.mem (sv (varying_sub _ _ _ s))) s
  have eq : varying E S C = block P x := by
    refine Subset.antisymm ?_ sub
    intro y hy
    obtain ⟨u,r⟩ := mem_varying.mp hy
    exact same y u (r.mono ca (Subset.refl _))
  exact ⟨eq.symm ▸ p.has (sv (varying_sub _ _ _ s)),fun y u n r => n (sub (same y u r))⟩

theorem pin_persists (p : Parts V P) (c : Calm E S C Q)
    (r : Refines P Q) (b : varying E S C ∈ P) :
    varying E S C ∈ Q := by
  obtain ⟨X,x,l⟩ := r b
  obtain ⟨s,m⟩ := p.ne b
  rwa [Subset.antisymm l (c.varying_block x (l m) m)]

theorem complete_before (n : nbhd E V C = S)
    (cm : C ⊆ A) (ab : A ⊆ B)
    (hom : ∀ y ∈ S, y ∉ varying E S C → ¬ Red E B {y}) :
    ∀ x ∈ A, ∀ y ∈ S, y ∉ varying E S C → Adj E x y := by
  intro x u y v z
  obtain ⟨_,_,a,m,e⟩ := mem_nbhd.mp (n.symm ▸ v : y ∈ nbhd E V C)
  exact ink_one.mp ((uniform (hom _ v z) (ab u) (mem_singleton_self _)
    (ab (cm m)) (mem_singleton_self _)).trans (ink_one.mpr e.symm))

end
end Lax715214Proofs
