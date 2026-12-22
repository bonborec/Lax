import Lax833301.ThreePartition
import Mathlib.Data.List.FinRange

/-! Natural-number indices for the item paths and the RAM input. -/
namespace Lax334601Proofs.Indexing

abbrev Instance := Lax833301.ThreePartition.Instance
abbrev Solves := Lax833301.ThreePartition.Instance.Positive

def Instance.a (A : Instance) (i : ℕ) :=
  if h : i < 3*A.m then A.size ⟨i,h⟩ else 0

theorem Instance.bounds (A : Instance) (i : ℕ) (h : i < 3*A.m) :
    A.b < 4*A.a i ∧ 2*A.a i < A.b := by
  rw [Instance.a, dif_pos h]
  exact ⟨A.large _, A.small _⟩

theorem indices (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

theorem weights (A : Instance) :
    (List.range (3*A.m)).map A.a = (List.finRange (3*A.m)).map A.size := by
  rw [indices, List.map_map]
  simp [Function.comp_def, Instance.a]

theorem Instance.sum_weights (A : Instance) :
    ((List.range (3*A.m)).map A.a).sum = A.m*A.b := by
  rw [weights, ← List.sum_toFinset _ (List.nodup_finRange _)]
  simpa using A.total

def unary (A : Instance) : List ℕ :=
  (A.m :: A.b :: (List.range (3*A.m)).map A.a).flatMap
    fun n => List.replicate n 1 ++ [0]

theorem bits (A : Instance) : A.bits.map Bool.toNat = unary A := by
  unfold unary
  rw [weights]
  simp [Lax833301.ThreePartition.Instance.bits, Lax429075.Encoding.encodeNat,
    List.ofFn_eq_map, List.flatMap_def, Function.comp_def]

theorem indexed (A : Instance) : Solves A ↔
    ∃ f : ℕ → ℕ, (∀ j, j < 3*A.m → f j < A.m) ∧
      ∀ q, q < A.m →
        let l := (List.range (3*A.m)).filter fun j => f j == q
        l.length = 3 ∧ (l.map A.a).sum = A.b := by
  have conv (f : ℕ → ℕ) (g : Fin (3*A.m) → Fin A.m)
      (agree : ∀ i, f i.val = (g i).val) (q : Fin A.m) :
      let l := (List.range (3*A.m)).filter fun j => f j == q.val
      let S := Finset.univ.filter fun i => g i = q
      l.length = S.card ∧ (l.map A.a).sum = S.sum A.size := by
    let t := (List.finRange (3*A.m)).filter fun i => f i.val == q.val
    have e : t.toFinset = Finset.univ.filter fun i => g i = q := by
      ext i
      simp [t, agree, Fin.ext_iff]
    have nd : t.Nodup := (List.nodup_finRange _).filter _
    dsimp only
    rw [indices,List.filter_map,← e,List.toFinset_card_of_nodup nd,List.sum_toFinset _ nd,
      List.length_map,List.map_map]
    simp [Function.comp_def,Instance.a,t]
  constructor
  · rintro ⟨g,hg⟩
    let f (i : ℕ) := if h : i < 3*A.m then (g ⟨i,h⟩).val else 0
    refine ⟨f, fun j h => by simp [f,h], fun q h => ?_⟩
    have e := conv f g (by simp [f]) ⟨q,h⟩
    exact ⟨e.1.trans (hg _).1,e.2.trans (hg _).2⟩
  · rintro ⟨f,hf,h⟩
    let g (i : Fin (3*A.m)) : Fin A.m := ⟨f i, hf i i.isLt⟩
    refine ⟨g,fun q => ?_⟩
    have e := conv f g (fun _ => rfl) q
    exact ⟨e.1.symm.trans (h q q.isLt).1,e.2.symm.trans (h q q.isLt).2⟩

end Lax334601Proofs.Indexing
