import Lax715214Proofs.Selection

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {I : Type} {C : Context I} {e : I → Edges}
    {v j : I → Vertices} {p : I → Family} {u : I → Vertices × ℕ}

theorem Can.getThreshold (cp : Can C p) (kb : Small C (fun i => Lax715214Proofs.cap (p i))) :
    Can C (fun i => threshold (p i)) :=
  ((Can.lit C 1000000).mul (cp.cap.profileBoundCalc (.lit _ 10) kb (.lit _ 10)) |>.add cp.cap).add
    (.lit _ 1)

theorem Small.getThreshold (kb : Small C (fun i => cap (p i))) :
    Small C (fun i => threshold (p i)) :=
  ((Small.lit C 1000000).mul (kb.profileBoundCalc (.lit _ 10)) |>.add kb).add (.lit _ 1)

theorem Small.getCompBound (kb : Small C (fun i => cap (p i))) :
    Small C (fun i => compBound (p i) (threshold (p i))) :=
  kb.getThreshold.mul ((Small.lit _ 2).pow ((Small.lit _ 5).mul kb))

theorem Can.repeatedCalc (ce : Can C e) (cv : Can C v) (cj : Can C j) (cp : Can C p)
    (cu : Can C u) (kb : Small C (fun i => Lax715214Proofs.cap (p i)))
    (kj : Small C (fun i => (j i).card)) (dis : ∀ i, Disjoint (v i) (j i))
    (hit : ∀ i, Hits (e i) (v i) (p i))
    (h : ∀ i, u i ∈ Lax715214Proofs.best (e i) (v i) (p i) (threshold (p i))) :
    Can C (fun i => repeated (e i) (v i) (j i) (p i) (u i)) := by
  let F := fun i => Lax715214Proofs.branches (e i) (v i) (u i).1 (u i).2
  have cf : Can C F := ce.branches cv cu.fst cu.snd
  have ks := kb.of_le (g := fun i => (u i).1.card) fun i => best_card (h i)
  have a := (ce.lift F).profileCalc (cu.fst.lift _) (cj.lift _) cf.member (cp.lift _)
    (ks.lift _) (kj.lift _) (kb.lift _) (kb.getCompBound.lift _)
    (fun z => few_branch (hit z.1) (threshold_high _) (h z.1) z.2.property)
    (fun z => (dis z.1).mono_left ((branch_sub z.2.property).trans sdiff_subset))
  unfold repeated peers
  apply cf.filter
  apply Can.lt (Can.lit _ _)
  apply Can.card
  apply (cf.lift F).filter
  apply Can.eq _ (a.lift _)
  exact ((ce.lift F).lift _).profileCalc ((cu.fst.lift F).lift _) ((cj.lift F).lift _)
    (cf.lift F).member ((cp.lift F).lift _) ((ks.lift F).lift _) ((kj.lift F).lift _)
    ((kb.lift F).lift _) ((kb.getCompBound.lift F).lift _)
    (fun z => few_branch (hit z.1.1) (threshold_high _) (h z.1.1) z.2.property)
    (fun z => (dis z.1.1).mono_left ((branch_sub z.2.property).trans sdiff_subset))

theorem Can.candidatesCalc (ce : Can C e) (cv : Can C v) (cj : Can C j) (cp : Can C p)
    (kb : Small C (fun i => Lax715214Proofs.cap (p i)))
    (kj : Small C (fun i => (j i).card)) (dis : ∀ i, Disjoint (v i) (j i))
    (hit : ∀ i, Hits (e i) (v i) (p i)) :
    Can C (fun i => candidates (e i) (v i) (j i) (p i)) := by
  have b := ce.best cv cp (cp.getThreshold kb) kb
  apply b.biUnion
  exact (ce.lift _).repeatedCalc (cv.lift _) (cj.lift _) (cp.lift _) b.member
    (kb.lift _) (kj.lift _) (fun z => dis z.1) (fun z => hit z.1) (fun z => z.2.property)

end
end Lax715214Proofs
