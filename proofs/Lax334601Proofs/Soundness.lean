import Lax334601Proofs.Paths
import Lax334601Proofs.Packing
import Mathlib.Order.Interval.Finset.Nat

namespace Lax334601Proofs.Scene
open Lax334601Proofs.Indexing Body Role Vertex
variable {A : Instance} {s : Scene A} {t : ℕ} {x y z : Vertex}
variable {a b c : Piece A} {i j : ℕ} {g : Role}
open Packing
noncomputable section

def box (s : Scene A) (a : Piece A) := s.pos a / width A

theorem range_box (s : Scene A) (a : Piece A) : s.box a < A.m := by
  rw [box,Nat.div_lt_iff_lt_mul (width_pos A),← slots_width]
  exact (s.pos_spec a).1

theorem Neighbor.box_le (h : Neighbor a b) (s : Scene A) : s.box b ≤ s.box a := by
  by_contra! hlt
  let m := s.box b * width A
  have lo : s.pos a < m := (Nat.div_lt_iff_lt_mul (width_pos A)).mp hlt
  have up : m ≤ s.pos b := Nat.div_mul_le_self _ _
  have lt := up.trans_lt (s.pos_spec b).1
  have left := (s.pos_spec a).2.2.le.trans (s.monoT lo lt.le)
  have right := (s.monoT up (s.pos_spec b).1.le).trans (s.pos_spec b).2.1.le
  have hm : m-1+1 = m := by omega
  apply boundary (s := s) (x := P a) (i := m-1) (by omega) _ _ rfl
  · rw [hm]
    exact dvd_mul_left _ _
  · rw [hm]
    exact h.retain left right

def binOf (s : Scene A) (j : ℕ) :=
  if hj : j < 3*A.m then s.box (firstPiece A j hj) else 0

theorem binOf_spec (s : Scene A) (a : Piece A) : s.box a = s.binOf a.j := by
  rw [binOf,dif_pos a.hj]
  refine propagate (Q := fun b => s.box b = s.box (firstPiece A a.j a.hj))
    (fun b c h ih => ?_) (a := firstPiece A a.j a.hj) rfl rfl
  exact (le_antisymm (h.box_le s) (h.symm.box_le s)).trans ih

open scoped Classical

def centers (s : Scene A) (j : ℕ) :=
  (Finset.range (slots A)).filter (fun i => ∃ a : Piece A, a.j = j ∧ s.Center a ∧ s.pos a = i)

theorem one_skip (s : Scene A) (j : ℕ) :
    ∃ k, ∀ a : Piece A, a.j = j → Interior a → a.k ≠ k → s.Center a := by
  by_cases h : ∃ a : Piece A, a.j = j ∧ Interior a ∧ ¬s.Center a
  · obtain ⟨a,ha,ia,na⟩ := h
    refine ⟨a.k,fun b hb ib ne => ?_⟩
    by_contra nb
    exact ne (congrArg Piece.k (exceptions nb na ib ia (hb.trans ha.symm)))
  · exact ⟨0,fun a ha ia _ => by_contra fun hn => h ⟨a,ha,ia,hn⟩⟩

theorem centers_cost (s : Scene A) (hj : j < 3*A.m) : cost A j ≤ (s.centers j).card := by
  obtain ⟨e,he⟩ := s.one_skip j
  let L := 14 * A.a j
  let good := (Finset.range L).filter fun k => 1 < k ∧ k ≠ e
  have count : cost A j ≤ good.card := by
    have sub : Finset.range L ⊆ good ∪ ({0,1,e} : Finset ℕ) := by
      intro k hk
      simp only [Finset.mem_union,good,Finset.mem_filter,hk,true_and,Finset.mem_insert,
        Finset.mem_singleton]
      omega
    have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have h3 : ({0,1,e} : Finset ℕ).card ≤ 3 := by
      exact (Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _)
    rw [Finset.card_range] at h
    change L - 3 ≤ _
    omega
  let f (k : ℕ) := if hk : 1 < k ∧ k < L then s.pos ⟨j,k,hj,by omega,hk.2.le⟩ else 0
  have spec (k) (hk : k ∈ good) :
      ∃ a : Piece A, a.j = j ∧ a.k = k ∧ s.Center a ∧ s.pos a = f k := by
    obtain ⟨lt,lo,ne⟩ := Finset.mem_filter.mp hk
    have up := Finset.mem_range.mp lt
    exact ⟨⟨j,k,hj,by omega,up.le⟩,rfl,rfl,he _ rfl ⟨lo,up⟩ ne,
      by simp [f,lo,up]⟩
  apply count.trans
  apply Finset.card_le_card_of_injOn f
  · intro k hk
    obtain ⟨a,ha,_,ca,eq⟩ := spec k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (eq ▸ (s.pos_spec a).1),a,ha,ca,eq⟩
  · intro k hk l hl eq
    obtain ⟨a,_,ka,ca,ea⟩ := spec k hk
    obtain ⟨b,_,kb,cb,eb⟩ := spec l hl
    have := center_unique ca cb (ea.trans (eq.trans eb.symm))
    exact ka.symm.trans ((congrArg Piece.k this).trans kb)

theorem centers_sum (s : Scene A) (l : List ℕ) (nd : l.Nodup)
    (bounds : ∀ j ∈ l, j < 3*A.m) :
    (l.map (cost A)).sum ≤ (l.toFinset.biUnion s.centers).card := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨hj,hl⟩ := List.forall_mem_cons.mp bounds
    have disj : Disjoint (s.centers j) (l.toFinset.biUnion s.centers) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨k,hk,h2⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨a,ha,ca,ea⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨b,hb,cb,eb⟩ := (Finset.mem_filter.mp h2).2
      have eq := center_unique ca cb (ea.trans eb.symm)
      have : k = j := hb.symm.trans ((congrArg Piece.j eq.symm).trans ha)
      exact nm (this ▸ List.mem_toFinset.mp hk)
    rw [List.map_cons,List.sum_cons,List.toFinset_cons,Finset.biUnion_insert,
      Finset.card_union_of_disjoint disj]
    exact Nat.add_le_add (s.centers_cost hj) (ih nd hl)

theorem centers_capacity (s : Scene A) (q : ℕ) :
    ((bin s.binOf (List.range (3*A.m)) q).map (cost A)).sum ≤ 14*A.b := by
  let l := bin s.binOf (List.range (3*A.m)) q
  have spec (j : ℕ) : j ∈ l → j < 3*A.m ∧ s.binOf j = q := by simp [l,bin]
  have sub : l.toFinset.biUnion s.centers ⊆ Finset.Ico (q*width A) ((q+1)*width A) := by
    intro i hi
    obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨a,ha,_,rfl⟩ := (Finset.mem_filter.mp h).2
    have eq := (s.binOf_spec a).trans (ha ▸ (spec j (List.mem_toFinset.mp hj)).2)
    rw [← eq, Finset.mem_Ico]
    exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul (width_pos A)).mp (Nat.lt_succ_self _)⟩
  apply (s.centers_sum l (List.nodup_range.filter _) (fun j hj => (spec j hj).1)).trans
  apply (Finset.card_le_card sub).trans
  rw [Nat.card_Ico,Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel_left]
  exact le_rfl

theorem solve (s : Scene A) : Solves A := by
  refine recover A s.binOf (fun j hj => ?_) (fun q _ => s.centers_capacity q)
  rw [binOf,dif_pos hj]
  exact s.range_box _

open Lax271696.CliqueExpr Chain

theorem soundness {e : Tree A} (h : ValidFor e (Reduction.graph A)) : Solves A :=
  (extract h).some.solve

end
end Lax334601Proofs.Scene
