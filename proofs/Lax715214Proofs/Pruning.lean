import Lax715214Proofs.CanSelect
import Lax715214Proofs.Bramble

/-! Iterating the reduction until the remaining graph satisfies the
component bound. This separates the charge for the entire algorithm
from the combinatorial proof of the insertion property. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def pick (F : Family) : Vertices :=
  if h : elems F ≠ [] then (elems F).head h else ∅

theorem pick_mem {F : Family} (h : F.Nonempty) : pick F ∈ F := by
  obtain ⟨D,m⟩ := h
  have a := mem_elems.mpr m
  have b : elems F ≠ [] := by intro e; simp [e] at a
  rw [pick,dif_pos b]
  exact mem_elems.mp (List.head_mem b)

theorem pick_empty {F : Family} (h : ¬ F.Nonempty) : pick F = ∅ := by
  unfold pick
  split
  · rename_i e
    exact (h ⟨_,mem_elems.mp (List.head_mem e)⟩).elim
  rfl

def prune (E : Edges) (V J : Vertices) (bags : Family) : ℕ → Vertices
  | 0 => V
  | i+1 => let X := prune E V J bags i
           X \ pick (candidates E X J bags)

variable {E : Edges} {V J D : Vertices} {bags : Family}

theorem prune_sub (E : Edges) (V J : Vertices) (bags : Family) (i : ℕ) :
    prune E V J bags i ⊆ V := by
  induction i with
  | zero => exact Subset.rfl
  | succ i ih => rw [prune]; exact sdiff_subset.trans ih

theorem prune_count (E : Edges) (V J : Vertices) (bags : Family) (i : ℕ)
    (h : (candidates E (prune E V J bags i) J bags).Nonempty) :
    (prune E V J bags i).card + i ≤ V.card ∧ 0 < (prune E V J bags i).card := by
  have pos (X : Vertices) (u : (candidates E X J bags).Nonempty) :
      ∃ x ∈ X, x ∈ pick (candidates E X J bags) := by
    obtain ⟨S,_,d,_⟩ := candidates_spec (pick_mem u)
    obtain ⟨x,hx⟩ := (comp_conn d).1
    exact ⟨x,(mem_sdiff.mp ((comps_parts _ _).sub d hx)).1,hx⟩
  induction i with
  | zero =>
    rw [prune] at h
    obtain ⟨x,hx,_⟩ := pos _ h
    change V.card + 0 ≤ V.card ∧ 0 < V.card
    have := card_pos.mpr (show V.Nonempty from ⟨_,hx⟩)
    omega
  | succ i ih =>
    obtain ⟨y,hy,_⟩ := pos _ h
    refine ⟨?_,card_pos.mpr ⟨_,hy⟩⟩
    rw [prune] at h ⊢
    by_cases b : (candidates E (prune E V J bags i) J bags).Nonempty
    · obtain ⟨x,hx,m⟩ := pos _ b
      have z := ih b
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨sdiff_subset (s := prune E V J bags i) (t := pick (candidates E (prune E V J bags i) J bags)),
          fun e => (mem_sdiff.mp (e.symm ▸ hx)).2 m⟩)
      omega
    simp only [pick_empty b,sdiff_empty] at h
    exact (b h).elim

theorem prune_few (h : Hits E V bags) (k : J.card ≤ 10) :
    Few E (prune E V J bags V.card) bags (compBound bags (threshold bags)) := by
  apply candidates_stop k _ (h.mono (prune_sub _ _ _ _ _))
  intro a
  obtain ⟨le,pos⟩ := prune_count _ _ _ _ _ a
  omega

variable {I : Type} {C : Context I} {e : I → Edges} {v j : I → Vertices} {p : I → Family}

theorem Can.pickCalc (cp : Can C p) : Can C (fun i => pick (p i)) := by
  have b : Can C (fun i => Lax715214Proofs.elems (p i) ≠ []) := by fpt
  apply b.byCases
  · exact ((cp.elems.pull _).head (fun x => x.property)).congr (fun x => (dif_pos x.property).symm)
  exact (Can.empty _).congr fun x => by rw [pick,dif_neg x.property]

theorem Can.pruneCalc (ce : Can C e) (cv : Can C v) (cj : Can C j) (cp : Can C p)
    (kb : Small C (fun i => Lax715214Proofs.cap (p i)))
    (kj : Small C (fun i => (j i).card)) (dis : ∀ i, Disjoint (v i) (j i))
    (hit : ∀ i, Hits (e i) (v i) (p i)) :
    Can C (fun i => prune (e i) (v i) (j i) (p i) (v i).card) := by
  let f := fun i => prune (e i) (v i) (j i) (p i)
  refine cv.card.subsets (f := f) cv cv (fun _ _ _ => prune_sub _ _ _ _ _) ?_
  intro _ ih
  have a := (ce.inRound _ f).candidatesCalc ih (cj.inRound _ f) (cp.inRound _ f)
    (kb.extend _ _) (kj.extend _ _) (fun z => (dis z.1).mono_left (prune_sub _ _ _ _ _))
    (fun z => (hit z.1).mono (prune_sub _ _ _ _ _))
  exact ih.sdiff a.pickCalc

def InsertionRule : Prop :=
  ∀ (E : Edges) (V J : Vertices) (bags : Family) (D : Vertices), Hits E V bags →
    J.card = 10 → Disjoint V J → D ∈ candidates E V J bags →
    Accept E (V \ D) → Accept E V

theorem prune_iff (rule : InsertionRule) (hit : Hits E V bags)
    (k : J.card = 10) (dis : Disjoint V J) (i : ℕ) :
    Accept E (prune E V J bags i) ↔ Accept E V := by
  refine ⟨?_,fun a => a.project (prune_sub _ _ _ _ _)⟩
  induction i with
  | zero => exact id
  | succ i ih =>
    rw [prune]
    by_cases b : (candidates E (prune E V J bags i) J bags).Nonempty
    · exact fun a => ih (rule _ _ _ _ _ (hit.mono (prune_sub _ _ _ _ _)) k
        (dis.mono_left (prune_sub _ _ _ _ _)) (pick_mem b) a)
    simpa only [pick_empty b,sdiff_empty] using ih

theorem Instance.algorithm (rule : InsertionRule) :
    Can ctx (fun i => Accept i.edges (range i.n)) := by
  have kb : Small ctx (fun i => cap i.bags) :=
    ((Small.par ctx).add (.lit _ 1)).of_le fun i => cap_le i.bag_card
  have cj : Can ctx (fun i => reserve i.n) := by
    have := can_n
    unfold reserve; fpt
  have res := can_edges.pruneCalc can_vertices cj can_bags kb
    ((Small.lit _ 10).of_le fun _ => (reserve_card _).le)
    (fun _ => reserve_disj (Subset.refl _)) hits
  exact (can_edges.sparse res can_bags kb kb.getCompBound
    (fun i => prune_few i.hits (reserve_card _).le)
    (fun i => i.hits.mono (prune_sub _ _ _ _ _))).iff
      fun i => prune_iff rule i.hits (reserve_card _) (reserve_disj (Subset.refl _)) _

end
end Lax715214Proofs
