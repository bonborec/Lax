import Lax715214Proofs.Queries
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Selection of the branch family. A size threshold allows retaining all
ties. Empty separators are allowed, so that disconnected instances are
treated by the same construction. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def flat (F : Family) : Vertices := F.biUnion id

@[simp] theorem mem_flat {x : ℕ} {F : Family} : x ∈ flat F ↔ ∃ X ∈ F, x ∈ X :=
  mem_biUnion

def cap (bags : Family) : ℕ := (bags.biUnion fun B => range B.card).card

def branches (E : Edges) (V S : Vertices) (d : ℕ) :=
  (comps E (V \ S)).filter fun D => nbhd E V D = S ∧ D.card ≤ d

def options (E : Edges) (V : Vertices) (bags : Family) (M : ℕ) :=
  (((bags.biUnion powerset) ×ˢ range (V.card+1))).filter fun p =>
    M ≤ (branches E V p.1 p.2).card

def best (E : Edges) (V : Vertices) (bags : Family) (M : ℕ) :=
  (options E V bags M).filter fun p => ∀ r ∈ options E V bags M, p.2 ≤ r.2

def Few (E : Edges) (V : Vertices) (bags : Family) (q : ℕ) :=
  ∀ W ∈ choices 4 bags, (comps E (V \ flat W)).card ≤ q

def compBound (bags : Family) (M : ℕ) := M * 2^(5*cap bags)

variable {bags F W : Family} {M d b : ℕ} {E : Edges} {V S D B X : Vertices}

theorem le_cap (h : B ∈ bags) : B.card ≤ cap bags := by
  rw [← card_range B.card]
  exact card_le_card fun _ hx => mem_biUnion.mpr ⟨B,h,hx⟩

theorem cap_le (h : ∀ B ∈ bags, B.card ≤ b) : cap bags ≤ b := by
  conv_rhs => rw [← card_range b]
  apply card_le_card
  intro x hx
  obtain ⟨B,hb,m⟩ := mem_biUnion.mp hx
  exact range_mono (h _ hb) m

theorem flat_card (h : W ∈ choices d bags) : (flat W).card ≤ d * cap bags :=
  (card_biUnion_le_card_mul W id _ (fun _ hw => le_cap ((mem_choices.mp h).1 hw))).trans
    (Nat.mul_le_mul_right _ (mem_choices.mp h).2)

@[simp] theorem mem_branches : D ∈ branches E V S d ↔
    D ∈ comps E (V \ S) ∧ nbhd E V D = S ∧ D.card ≤ d := mem_filter

theorem branch_sub (h : D ∈ branches E V S d) : D ⊆ V \ S :=
  (comps_parts _ _).sub (mem_branches.mp h).1

theorem branch_conn (h : D ∈ branches E V S d) : Conn E D :=
  comp_conn (mem_branches.mp h).1

theorem branch_adj (h : D ∈ branches E V S d) {x : ℕ} (hx : x ∈ S) :
    ∃ y ∈ D, Adj E x y := by
  rw [← (mem_branches.mp h).2.1] at hx
  exact (mem_nbhd.mp hx).2.2

theorem branch_cover (h : D ∈ branches E V S d) : S ⊆ V := by
  rw [← (mem_branches.mp h).2.1]
  exact fun _ hx => (mem_nbhd.mp hx).1

theorem branch_bag (hit : Hits E V bags) (many : cap bags < (branches E V S d).card) :
    ∃ B ∈ bags, S ⊆ B := by
  let A := branches E V S d
  let R := (S ×ˢ A).image fun t => insert t.1 t.2
  have rep {T} (h : T ∈ R) : ∃ x ∈ S, ∃ D ∈ A, T = insert x D := by
    obtain ⟨⟨x,D⟩,hp,rfl⟩ := mem_image.mp h
    exact ⟨x,(mem_product.mp hp).1,D,(mem_product.mp hp).2,rfl⟩
  have ok : ∀ T ∈ R, T ⊆ V ∧ Conn E T := by
    intro T ht
    obtain ⟨x,hx,D,hd,rfl⟩ := rep ht
    obtain ⟨y,hy,e⟩ := branch_adj hd hx
    exact ⟨insert_subset (branch_cover hd hx) ((branch_sub hd).trans sdiff_subset),
      (branch_conn hd).add hy e.symm⟩
  have touch : ∀ T ∈ R, ∀ U ∈ R, Touch E T U := by
    intro T ht U hu
    obtain ⟨x,hx,D,hd,rfl⟩ := rep ht
    obtain ⟨y,hy,B,hb,rfl⟩ := rep hu
    obtain ⟨z,hz,e⟩ := branch_adj hb hx
    exact ⟨_,mem_insert_self _ _,_,mem_insert_of_mem hz,.inr e⟩
  obtain ⟨B,hb,meet⟩ := hit R ok touch
  refine ⟨B,hb,fun x hx => ?_⟩
  by_contra miss
  apply (Nat.not_lt_of_le ((card_le_card_of_surjOn
    (s := B) (t := A) (block (comps E (V \ S))) ?_).trans (le_cap hb))) many
  intro D hd
  have mem : insert x D ∈ R := mem_image.mpr ⟨(x,D),mem_product.mpr ⟨hx,hd⟩,rfl⟩
  obtain ⟨y,hy⟩ := meet _ mem
  obtain ⟨hy,hb⟩ := mem_inter.mp hy
  rcases mem_insert.mp hy with rfl | hy
  · exact False.elim (miss hb)
  exact ⟨y,hb,(comps_parts _ _).block_eq (mem_branches.mp hd).1 hy⟩

theorem mem_options {p : Vertices × ℕ} :
    p ∈ options E V bags M ↔ (∃ B ∈ bags, p.1 ⊆ B) ∧ p.2 ≤ V.card ∧
      M ≤ (branches E V p.1 p.2).card := by
  simp [options,Nat.lt_succ_iff,and_assoc]

theorem best_exists (h : (options E V bags M).Nonempty) : (best E V bags M).Nonempty := by
  obtain ⟨p,hp,u⟩ := exists_min_image _ Prod.snd h
  exact ⟨p,mem_filter.mpr ⟨hp,u⟩⟩

theorem best_card {p : Vertices × ℕ} (h : p ∈ best E V bags M) : p.1.card ≤ cap bags := by
  obtain ⟨B,hb,l⟩ := (mem_options.mp (mem_filter.mp h).1).1
  exact (card_le_card l).trans (le_cap hb)

theorem comp_boundary (h : D ∈ comps E (X \ B)) :
    nbhd E V D ⊆ nbhd E V X ∪ B := by
  intro u hu
  obtain ⟨uv,nd,v,hv,e⟩ := mem_nbhd.mp hu
  by_cases ux : u ∈ X
  · exact mem_union_right _ (comp_nbhd h (mem_nbhd.mpr ⟨ux,nd,v,hv,e⟩))
  exact mem_union_left _ (mem_nbhd.mpr
    ⟨uv,ux,v,(mem_sdiff.mp ((comps_parts _ _).sub h hv)).1,e⟩)

theorem few_of (hit : Hits E V bags) (high : cap bags < M) (xv : X ⊆ V)
    (boundary : (nbhd E V X).card ≤ cap bags)
    (minimal : ∀ p ∈ options E V bags M, X.card ≤ p.2) :
    Few E X bags (compBound bags M) := by
  intro W hw
  let L := nbhd E V X ∪ flat W
  let C := comps E (X \ flat W)
  have size : L.powerset.card ≤ 2 ^ (5*cap bags) := by
    rw [card_powerset]
    apply Nat.pow_le_pow_right (by decide)
    exact (card_union_le _ _).trans (by have := flat_card hw; omega)
  apply le_trans _ (Nat.mul_le_mul_left M size)
  apply card_le_mul_card_image_of_maps_to (f := nbhd E V)
    (fun _ h => mem_powerset.mpr (comp_boundary h))
  intro S hs
  by_cases eq : X ∈ C
  · have le : C ⊆ {X} := fun D hd => mem_singleton.mpr
      ((comps_parts _ _).eq hd eq (((comps_parts _ _).sub hd).trans sdiff_subset))
    apply (card_le_card ((filter_subset _ _).trans le)).trans
    rw [card_singleton]; omega
  by_contra! h
  have large : M < (branches E V S (X.card-1)).card := by
    apply h.trans_le
    apply card_le_card
    intro D hd
    obtain ⟨hc,hn⟩ := mem_filter.mp hd
    have le := ((comps_parts _ _).sub hc).trans sdiff_subset
    have ne : D ≠ X := fun e => eq (e ▸ hc)
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨le,ne⟩)
    exact mem_branches.mpr ⟨hn ▸ (comp_conn hc).comp (le.trans xv),hn,by omega⟩
  have maxd := card_le_card xv
  have opt : (S,X.card-1) ∈ options E V bags M :=
    mem_options.mpr ⟨branch_bag hit (high.trans large),by dsimp;omega,large.le⟩
  obtain ⟨D,hd⟩ := card_pos.mp ((Nat.zero_le M).trans_lt large)
  have pos := card_pos.mpr (branch_conn hd).1
  have a := (mem_branches.mp hd).2.2
  have l : X.card ≤ X.card-1 := minimal _ opt
  omega

theorem few_stop (hit : Hits E V bags) (high : cap bags < M)
    (h : ¬(best E V bags M).Nonempty) : Few E V bags (compBound bags M) := by
  apply few_of hit high (Subset.refl V) _ fun p hp => False.elim (h (best_exists ⟨p,hp⟩))
  simp [nbhd]

theorem few_branch (hit : Hits E V bags) (high : cap bags < M)
    {p : Vertices × ℕ} (h : p ∈ best E V bags M) (hd : D ∈ branches E V p.1 p.2) :
    Few E D bags (compBound bags M) := by
  apply few_of hit high ((branch_sub hd).trans sdiff_subset)
  · rw [(mem_branches.mp hd).2.1]; exact best_card h
  · exact fun _ hp => (mem_branches.mp hd).2.2.trans ((mem_filter.mp h).2 _ hp)

variable {I : Type} {C : Context I} {e : I → Edges} {v s : I → Vertices}
    {f : I → Family} {m n : I → ℕ}

theorem Can.flat (h : Can C f) : Can C (fun i => flat (f i)) :=
  h.biUnion (f := fun _ => id) h.member

theorem Can.cap (h : Can C f) : Can C (fun i => Lax715214Proofs.cap (f i)) := by
  unfold Lax715214Proofs.cap; fpt

theorem Can.branches (u : Can C e) (h : Can C v) (k : Can C s) (l : Can C n) :
    Can C (fun i => branches (e i) (v i) (s i) (n i)) := by
  unfold Lax715214Proofs.branches
  fpt [Can.comps,Can.nbhd]

theorem Can.options (u : Can C e) (h : Can C v) (g : Can C f) (l : Can C m)
    (b : Small C (fun i => Lax715214Proofs.cap (f i))) :
    Can C (fun i => options (e i) (v i) (f i) (m i)) := by
  have sub : Can C (fun i => (f i).biUnion Finset.powerset) :=
    g.biUnion (f := fun _ => Finset.powerset) (g.member.powerset
      ((b.extend Sigma.fst _).of_le fun j => le_cap j.2.property))
  unfold Lax715214Proofs.options
  fpt [Can.branches]

theorem Can.best (u : Can C e) (h : Can C v) (g : Can C f) (l : Can C m)
    (b : Small C (fun i => Lax715214Proofs.cap (f i))) :
    Can C (fun i => best (e i) (v i) (f i) (m i)) := by
  have := u.options h g l b
  unfold Lax715214Proofs.best
  apply Can.filter <;> fpt

end
end Lax715214Proofs
