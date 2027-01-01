import Lax715214Proofs.Replacement

/-! Running time for the experiments defining a branch profile. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {I : Type} {C : Context I} {e : I → Edges}
    {s j d : I → Vertices} {p : I → Family} {f : I → Frame}
    {n : I → ℕ} {c : I → Seed} {t : I → Table ℕ}

theorem Can.orderTest (cf : Can C f) (ct : Can C t) :
    Can C (fun i => Bij (Finset.range (f i).keys.card) (f i).keys (cell (t i))) := by
  have a : Can C (fun i =>
    (∀ x ∈ Finset.range (f i).keys.card, cell (t i) x ∈ (f i).keys) ∧
    (∀ x ∈ Finset.range (f i).keys.card, ∀ y ∈ Finset.range (f i).keys.card,
      cell (t i) x = cell (t i) y → x = y) ∧
    (∀ y ∈ (f i).keys, ∃ x ∈ Finset.range (f i).keys.card, cell (t i) x = y)) := by
    fpt [Can.getCell,Can.getKeys]
  exact a.iff fun _ => ⟨fun ⟨m,h,u⟩ => ⟨m,fun x y a b => h x a y b,u⟩,
    fun b => ⟨fun _ a => b.mem a,fun _ a _ k => b.inj a k,fun _ a => b.onto a⟩⟩

theorem Can.stampsCalc (cf : Can C f) : Can C (fun i => stamps (f i)) := by
  unfold stamps orders stamp tab
  dsimp only
  fpt [Can.orderTest,Can.getKeys,Can.getTags,Can.getMatrix,Can.getCell]

theorem Can.trialCalc (ce : Can C e) (cd : Can C d) (cc : Can C c) :
    Can C (fun i => trial (e i) (d i) (c i)) := by
  unfold trial induced contacts
  fpt [Can.getHood]

theorem Can.marksCalc (ce : Can C e) (cs : Can C s) (cd : Can C d) (cj : Can C j) :
    Can C (fun i => marks (e i) (s i) (d i) (j i)) := by
  unfold marks pins rowTags
  fpt [Can.ink]

theorem Small.markSize (ks : Small C (fun i => (s i).card)) (kj : Small C (fun i => (j i).card)) :
    Small C (fun i => (markSpace (s i) (j i)).card) := by
  refine ((kj.add (ks.mul (.lit _ 2))).add (.lit _ 1)).of_le fun i => ?_
  unfold markSpace
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (card_union_le _ _).trans
  exact Nat.add_le_add card_image_le (card_image_le.trans (by rw [card_product,card_range]))

theorem Can.poolCalc (cs : Can C s) (cj : Can C j)
    (ks : Small C (fun i => (s i).card)) (kj : Small C (fun i => (j i).card)) :
    Can C (fun i => stampPool (markSpace (s i) (j i))) := by
  have a : Can C (fun i => markSpace (s i) (j i)) := by unfold markSpace; fpt
  have k := ks.markSize kj
  unfold stampPool palette
  fpt [Small.product,Small.powerset]

theorem Can.seedsCalc (cs : Can C s) (cj : Can C j)
    (ks : Small C (fun i => (s i).card)) (kj : Small C (fun i => (j i).card)) :
    Can C (fun i => seeds (s i) (j i)) := by
  unfold seeds
  fpt [Small.product,Small.powerset]

theorem Can.answersCalc (ce : Can C e) (cs : Can C s) (cd : Can C d) (cp : Can C p)
    (cc : Can C c) (ks : Small C (fun i => (s i).card))
    (kj : Small C (fun i => (c i).1.card))
    (kb : Small C (fun i => Lax715214Proofs.cap (p i))) (kn : Small C n)
    (few : ∀ i, Few (e i) (d i) (p i) (n i))
    (ag : ∀ i, Agrees (e i) (trial (e i) (d i) (c i)) (d i)) :
    Can C (fun i => answers (e i) (s i) (d i) (p i) (c i)) := by
  have st : Can C (fun i => startAt (d i) (c i)) := cd.singles.union cc.snd.fst
  have a := (ce.trialCalc cd cc).solveCalc (ce.marksCalc cs cd cc.fst)
    (cd.union cc.fst) cd cp st (kj.of_le fun i => card_le_card (by
      intro x hx
      exact (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2))
    ((ks.markSize kj).of_le fun i => card_le_card (marks_sub _ _ _ _ _))
    kb kn (fun i => (ag i).few (few i)) (fun _ => subset_union_left)
  have b := cs.poolCalc cc.fst ks kj
  unfold answers
  fpt [Can.stampsCalc]

theorem Can.profileCalc (ce : Can C e) (cs : Can C s) (cj : Can C j) (cd : Can C d)
    (cp : Can C p) (ks : Small C (fun i => (s i).card)) (kj : Small C (fun i => (j i).card))
    (kb : Small C (fun i => Lax715214Proofs.cap (p i))) (kn : Small C n)
    (few : ∀ i, Few (e i) (d i) (p i) (n i)) (dis : ∀ i, Disjoint (d i) (j i)) :
    Can C (fun i => profile (e i) (s i) (j i) (d i) (p i)) := by
  have a := cs.seedsCalc cj ks kj
  unfold profile
  apply Can.pair
  · unfold supports; fpt [Can.getHood]
  apply a.biUnion
  have b := (ce.lift _).answersCalc (cs.lift _) (cd.lift _) (cp.lift _) a.member
    (ks.lift _) ((kj.lift _).of_le fun z => card_le_card (mem_seeds.mp z.2.property).1)
    (kb.lift _) (kn.lift _) (fun z => few z.1) (fun z => trial_core (dis z.1) z.2.property)
  apply b.image
  fpt

end
end Lax715214Proofs
