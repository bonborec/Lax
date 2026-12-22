import Lax334601Proofs.Groups
import Lax334601Proofs.Packing

namespace Lax334601Proofs

set_option genSizeOfSpec false
set_option genInjectivity false

open Lax334601Proofs.Indexing Body Role Vertex Scene Packing
variable {A : Instance} {a b : Piece A} {i j k : ℕ}

/-- The first piece of item j occupies position start j + 1. -/
structure Order (A : Instance) where
  start : ℕ → ℕ
  even : ∀ j, start j % 2 = 0
  fits : ∀ j, j < 3*A.m → start j + 14*A.a j ≤ slots A
  unique : ∀ a b : Piece A, start a.j + a.k = start b.j + b.k → a = b
  cover : ∀ i, i < slots A → ∃ a : Piece A, start a.j + a.k = i+1
  cut : ∀ a : Piece A, width A ∣ start a.j + a.k → a.k = 14*A.a a.j

namespace Order

def before (A : Instance) (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => if j = x then 0 else A.a x + before A j xs

theorem before_bound (A : Instance) {l : List ℕ} (hj : j ∈ l) :
    before A j l + A.a j ≤ (l.map A.a).sum := by
  induction l with
  | nil => simp at hj
  | cons x l ih =>
    rw [before,List.map_cons,List.sum_cons]
    split
    · subst j; omega
    · have := ih ((List.mem_cons.mp hj).resolve_left (by assumption))
      omega

theorem before_unique (A : Instance) {l : List ℕ} (nd : l.Nodup) (hj : j ∈ l) (hk : k ∈ l)
    (lo : 14 * before A j l < i) (up : i ≤ 14 * (before A j l + A.a j))
    (lo' : 14 * before A k l < i) (up' : i ≤ 14 * (before A k l + A.a k)) : j = k := by
  induction l generalizing i with
  | nil => simp at hj
  | cons x l ih =>
    rw [before] at lo up lo' up'
    split_ifs at lo up lo' up' with h h' h'
    · exact h.trans h'.symm
    · subst j; omega
    · subst k; omega
    · apply ih (i := i-14*A.a x) (List.nodup_cons.mp nd).2
        ((List.mem_cons.mp hj).resolve_left h) ((List.mem_cons.mp hk).resolve_left h') <;> omega

theorem before_cover (A : Instance) {l : List ℕ} (nd : l.Nodup)
    (hi : i < 14 * (l.map A.a).sum) :
    ∃ j ∈ l, 14 * before A j l ≤ i ∧ i < 14 * (before A j l + A.a j) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons] at hi
    by_cases h : i < 14 * A.a x
    · exact ⟨x,by simp,by simp [before,h]⟩
    obtain ⟨nm,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨j,hj,lo,up⟩ := ih (i := i - 14*A.a x) nd (by omega)
    have ne : j ≠ x := fun e => nm (e ▸ hj)
    exact ⟨j,List.mem_cons_of_mem _ hj,by rw [before,if_neg ne]; omega⟩


theorem of_solution (h : Solves A) : Nonempty (Order A) := by
  obtain ⟨f,hf,hs⟩ := (indexed A).mp h
  let l q := bin f (List.range (3*A.m)) q
  have mem (q j) : j ∈ l q ↔ j < 3*A.m ∧ f j = q := by simp [l,bin]
  have nd (q) : (l q).Nodup := List.nodup_range.filter _
  have sum (q) (hq : q < A.m) : ((l q).map A.a).sum = A.b := (hs q hq).2
  let start j := f j * width A + 14 * before A j (l (f j))
  have inBin (j) (hj : j < 3*A.m) :
      f j * width A ≤ start j ∧ start j + 14*A.a j ≤ (f j + 1) * width A := by
    have := before_bound A ((mem (f j) j).mpr ⟨hj,rfl⟩)
    rw [sum _ (hf j hj)] at this
    rw [Nat.add_mul,Nat.one_mul]
    unfold start width
    omega
  have index (a : Piece A) : (start a.j + a.k - 1) / width A = f a.j := by
    obtain ⟨lo,up⟩ := inBin a.j a.hj
    have := a.bound
    have := a.hk
    apply Nat.le_antisymm
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (width_pos A)).mpr (by simp only [Nat.succ_eq_add_one]; omega))
    · exact (Nat.le_div_iff_mul_le (width_pos A)).mpr (by omega)
  refine ⟨start,?_,?_,?_,?_,?_⟩
  · intro j
    simp only [start,width,Nat.mul_left_comm (f j) 14]
    omega
  · intro j hj
    rw [slots_width]
    exact Nat.le_trans (inBin j hj).2 (Nat.mul_le_mul_right _ (hf j hj))
  · intro a b eq
    have same : f a.j = f b.j := by rw [← index a,← index b,eq]
    have ha := (mem (f b.j) a.j).mpr ⟨a.hj,same⟩
    have hb := (mem (f b.j) b.j).mpr ⟨b.hj,rfl⟩
    have eq' := eq
    simp only [start,same] at eq'
    have := a.bound
    have := b.bound
    have := a.hk
    have := b.hk
    have je := before_unique A (i := 14 * before A b.j (l (f b.j)) + b.k)
      (nd _) ha hb (by omega) (by omega) (by omega) (by omega)
    rw [je] at eq
    exact Piece.ext je (by omega)
  · intro i hi
    let q := i / width A
    have hq : q < A.m := (Nat.div_lt_iff_lt_mul (width_pos A)).mpr (by rwa [← slots_width])
    have lo : q * width A ≤ i := Nat.div_mul_le_self _ _
    have up : i < (q+1) * width A :=
      (Nat.div_lt_iff_lt_mul (width_pos A)).mp (Nat.lt_succ_self _)
    rw [Nat.add_mul,Nat.one_mul] at up
    obtain ⟨j,hj,hlo,hup⟩ := before_cover A (i := i - q * width A) (nd q)
      (by rw [sum q hq]; unfold width at *; omega)
    obtain ⟨hj,eq⟩ := (mem q j).mp hj
    have hs' : start j = q * width A + 14 * before A j (l q) := by simp [start,eq]
    exact ⟨⟨j,i+1-start j,hj,by omega,by omega⟩,by dsimp only; omega⟩
  · intro a dv
    obtain ⟨q,hq⟩ := dv
    obtain ⟨lo,up⟩ := inBin a.j a.hj
    have := a.hk
    have := a.bound
    have gt : f a.j < q := by
      apply Nat.lt_of_not_ge
      intro nq
      have := Nat.mul_le_mul_right (width A) nq
      rw [Nat.mul_comm (width A) q] at hq
      omega
    have le : (f a.j + 1) * width A ≤ q * width A := Nat.mul_le_mul_right _ gt
    rw [Nat.mul_comm (width A) q] at hq
    omega

end Order
end Lax334601Proofs
