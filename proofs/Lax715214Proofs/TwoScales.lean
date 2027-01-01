import Lax715214Proofs.FirstMass

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V : Vertices}
/-- Two local insertion opportunities with homogeneous ends. -/
def SimpleSite (H : History E V) (W : Vertices) (L : Family) (i : ℕ) :=
  (∃ A B, A ∈ H.part i ∧ B ∈ H.part i ∧ A ≠ B ∧ Broad E W A ∧ Broad E W B ∧
    Only E (H.part i) B A ∧ Plain E W (H.part i) A ∧ ∃ D ∈ L, Across E D A B ∧ D ⊆ B ∪ A) ∨
  ∃ D ∈ L, ∃ T ∈ L, D ≠ T ∧ ∃ A M B, Triad E W (H.part i) D T A M B ∧
    Only E (H.part i) A M ∧ Only E (H.part i) B M

variable {W X Y Z U A B M D T : Vertices} {P Q L K : Family}
    {k i j : ℕ} {H : History E V}

theorem many_exposed (H : History E V) (wv : W ⊆ V) (sep : Separated W (H.part j))
    (l : L ⊆ comps E W) (sub : K ⊆ L) (x : X ∈ H.part j) (pos : 1 < k)
    (many : 2*k ≤ (partials K X).card)
    (no : ∀ i ≤ j, ¬ SimpleSite H W L i) :
    ∃ i ≤ j, ∃ F ⊆ K, k ≤ F.card ∧ ∃ A B S, Exposed E W (H.part i) F A B S := by
  obtain ⟨Y,h,m⟩ := many_shared (H.parts j) (H.width j) wv sep (sub.trans l) x pos.le many
  have a : edgeFamily E K X Y ⊆ K := filter_subset _ _
  have f := a.trans sub
  have g := f.trans l
  have large := pos.trans_le m
  obtain ⟨i,u,v⟩ := expose H wv sep g large h
  rcases v with v|⟨A,B,z,b,r,D,d,q⟩|⟨D,d,T,t,n,w⟩
  · exact ⟨_,u,_,a,m,v⟩
  · have s := sep.earlier (H.refines u)
    exact (no i u (.inl ⟨A,B,z.1,z.2.1,z.2.2.1,z.broad s g large,z.symm.broad s g large,
      b,r,D,f d,z.2.2.2 D d,q⟩)).elim
  exact (no i u (.inr ⟨D,f d,T,f t,n,w⟩)).elim

theorem two_scales (H : History E V) (wv : W ⊆ V) (sep : Separated W (H.part j))
    (l : L ⊆ comps E W) (x : X ∈ H.part j) (many : 1000 ≤ (partials L X).card)
    (no : ∀ i ≤ j, ¬ SimpleSite H W L i) :
    ∃ r ≤ j, ∃ F ⊆ L, 500 ≤ F.card ∧ (∃ A B S, Exposed E W (H.part r) F A B S) ∧
      ∃ i ≤ r, ∃ G ⊆ F, 6 ≤ G.card ∧ (∃ A B S, Exposed E W (H.part i) G A B S) ∧
        ∀ Z ∈ H.part i, (near F Z).card ≤ 22 := by
  obtain ⟨r,u,F,f,n,A,B,S,h⟩ := many_exposed H wv sep l (Subset.refl _) x
    (by decide : 1 < 500) many no
  have card : 12 ≤ (near F A).card := by rw [h.shared.near_eq];omega
  obtain ⟨s,v,⟨Z,z,m⟩,b⟩ := first_mass H (f.trans l) (by decide : 1 < 12) h.shared.1 card
  rw [← h.shared.still_split (H.parts r) (H.refines v) z] at m
  have le := v.trans u
  obtain ⟨i,w,G,g,k,c⟩ := many_exposed H wv (sep.earlier (H.refines le)) l f z
    (by decide : 1 < 6) m (fun _ a => no _ (a.trans le))
  exact ⟨r,u,F,f,n,⟨_,_,_,h⟩,i,w.trans v,G,g,k,c,b i w⟩

end
end Lax715214Proofs
