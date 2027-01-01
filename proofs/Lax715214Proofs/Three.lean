import Lax715214Proofs.TriadSplit

/-! Following a pair of three-part paths backwards until both end
parts have a spare red slot. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B M D T : Vertices} {P Q L : Family}
    {H : History E V} {i : ℕ}

theorem Triad.left_split (H : History E V) (sep : Separated W (H.part i))
    (d : D ∈ comps E W) (t : T ∈ comps E W) (dt : D ≠ T)
    (a : A ∈ H.part i) (b : B ∈ H.part i) (ab : A ≠ B) (m : M ∈ H.part i) (y : Y ∈ H.part i)
    (h : Triad E W (merge (H.part i) A B) D T (A ∪ B) M Y) : Found H W D T i := by
  rcases h.first.split with f|f
  · exact ⟨_,_,_,h.end_child (H.parts i) (H.width i) sep d t dt a b ab m y f⟩
  rw [merge_comm,union_comm A B] at h
  exact ⟨_,_,_,h.end_child (H.parts i) (H.width i) sep d t dt b a ab.symm m y f⟩

theorem Triad.back (H : History E V) (wv : W ⊆ V) (sep : Separated W (H.part i))
    (d : D ∈ comps E W) (t : T ∈ comps E W) (dt : D ≠ T)
    (h : Triad E W (H.part (i+1)) D T X M Y) :
    Found H W D T i ∨ (Only E (H.part (i+1)) X M ∧ Only E (H.part (i+1)) Y M) := by
  rcases H.move i with eq|⟨A,a,B,b,ab,eq⟩
  · exact .inl ⟨_,_,_,eq.symm ▸ h⟩
  rw [eq] at h ⊢
  have keep {Z} (z : Z ∈ merge (H.part i) A B) (n : Z ≠ A ∪ B) : Z ∈ H.part i :=
    ((mem_merge.mp z).resolve_left n).1
  by_cases xm : X = A ∪ B
  · subst X
    exact .inl (h.left_split H sep d t dt a b ab (keep h.mid h.xm.symm) (keep h.right h.xy.symm))
  have x := keep h.left xm
  by_cases ym : Y = A ∪ B
  · subst Y
    exact .inl (h.symm.left_split H sep d t dt a b ab (keep h.mid h.ym.symm) x)
  have y := keep h.right ym
  by_cases mm : M = A ∪ B
  · subst M
    exact h.mid_split H wv sep d t dt a b ab x y
  exact .inl ⟨_,_,_,Triad.make sep d t dt x (keep h.mid mm) y h.xm h.ym h.xy h.first h.second⟩

theorem three_parts (H : History E V) (wv : W ⊆ V) (sep : Separated W (H.part i))
    (d : D ∈ comps E W) (t : T ∈ comps E W) (dt : D ≠ T) (k : Found H W D T i) :
    ∃ j ≤ i, ∃ X M Y, Triad E W (H.part j) D T X M Y ∧
      Only E (H.part j) X M ∧ Only E (H.part j) Y M := by
  induction i with
  | zero =>
    obtain ⟨_,_,_,h⟩ := k
    exact (h.bx.not_single (H.init ▸ h.left)).elim
  | succ i ih =>
    obtain ⟨X,M,Y,h⟩ := k
    have r := sep.earlier (H.refines (Nat.le_succ i))
    rcases h.back H wv r d t dt with u|u
    · obtain ⟨j,l,b⟩ := ih r u
      exact ⟨_,Nat.le_succ_of_le l,b⟩
    exact ⟨_,le_rfl,_,_,_,h,u⟩

end
end Lax715214Proofs
