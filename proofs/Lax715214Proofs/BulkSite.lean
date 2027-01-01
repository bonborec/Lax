import Lax715214Proofs.Band

/-! The two alternatives for the collection of whole branches. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V : Vertices}

def SpareAt (H : History E V) (P : ℕ → Vertices) (B : Vertices) (t : ℕ) :=
  Only E (H.part t) B (P t)

def BulkSite (H : History E V) (S : Vertices) (L : Family) (j : ℕ) :=
  ∃ i A X C F, Gathering H L i j A X C F ∧
    ∃ P, Follows H P ∧ P i = A ∧ P j = X ∧
      (AtOnce P F i j ∨
        ∃ a t b, i ≤ a ∧ b ≤ j ∧ Band H S C P a b ∧
          Window E (V \ S) P F (SpareAt H P (varying E S C)) a t b)

variable {S T X : Vertices} {L : Family} {j : ℕ}

theorem bulk_site (H : History E V) (c : Calm E S T (H.part j)) (sv : S ⊆ V)
    (l : L ⊆ comps E (V \ S)) (same : ∀ D ∈ L, nbhd E V D = S ∧ supports E S D = supports E S T)
    (ne : 1 < (supports E S T).card)
    (x : X ∈ H.part j) (mass : 250000 ≤ (near L X).card)
    (few : ∀ i ≤ j, ∀ A ∈ H.part i, (partials L A).card < 1000) :
    BulkSite H S L j := by
  obtain ⟨i,A,C,F,g⟩ := gather_whole H l x mass few
  obtain ⟨y,h⟩ := (H.parts i).ne g.start
  let P := fun t => block (H.part t) y
  have f : Follows H P := block_follows H ((H.parts i).sub g.start h)
  have pi : P i = A := (H.parts i).block_eq g.start h
  have pj : P j = X := (H.parts j).block_eq x (g.sub h)
  refine ⟨i,A,X,C,F,g,P,f,pi,pj,?_⟩
  by_cases z : AtOnce P F i j
  · exact .inl z
  have sub := g.donors.trans l
  have seq : Visits P F j i 10 := by
    refine Visits.schedule (G := F) (fun t _ b => (card_le_card
      (partials_mono g.donors (P t))).trans_lt (few t b _ (f.1 t))) z
      (Subset.refl _) g.le ?_ ?_ ((by decide : 2000 * 10 ≤ 200000).trans g.size)
      (fun _ m => (comp_conn (sub m)).1)
    · rw [pi]
      exact fun _ d => g.avoids _ d _ (mem_insert_self _ _)
    rw [pj]
    exact g.inside
  obtain ⟨nh,eq⟩ := same C g.early
  have nv : (varying E S C).Nonempty := by rw [varying_eq eq]; exact varying_ne ne
  obtain ⟨r,s,ir,sj,u,v⟩ := margins f (c.change eq) sv nv nh sub (l g.early)
    (by rw [pi];exact g.held) seq
  obtain ⟨a,t,b,ra,bs,w⟩ := choose_window f sdiff_subset
    ((c.separated (H.parts j)).earlier (H.refines sj)) sub
    (fun m p q => ⟨_,u.pin m p q⟩) v (SpareAt H P (varying E S C))
  exact .inr ⟨a,t,b,ir.trans ra,bs.trans sj,u.restrict ra bs,w⟩

end
end Lax715214Proofs
