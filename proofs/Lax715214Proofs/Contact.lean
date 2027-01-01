import Lax715214Proofs.Corridor

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B M D T S : Vertices} {P Q L K : Family}
    {i j : ℕ} {x : ℕ}

theorem first_contact (H : History E V)
    (le : i ≤ j) (no : Disjoint D (block (H.part i) x))
    (yes : (D ∩ block (H.part j) x).Nonempty) :
    ∃ r, i ≤ r ∧ r+1 ≤ j ∧ Disjoint D (block (H.part r) x) ∧
      (D ∩ block (H.part (r+1)) x).Nonempty := by
  induction j,le using Nat.le_induction with
  | base =>
    obtain ⟨_,u⟩ := yes
    exact (disjoint_left.mp no (mem_inter.mp u).1 (mem_inter.mp u).2).elim
  | succ j m ih =>
    by_cases h : Disjoint D (block (H.part j) x)
    · exact ⟨j,m,le_rfl,h,yes⟩
    obtain ⟨r,a,b,c⟩ := ih (not_disjoint_iff_nonempty_inter.mp h)
    exact ⟨r,a,Nat.le_succ_of_le b,c⟩

theorem Move.absorb (p : Parts V P) (m : Move P Q) (a : X ∈ P) (b : A ∈ Q)
    (l : X ⊆ A) (ne : X ≠ A) :
    ∃ U ∈ P, X ≠ U ∧ Q = merge P X U ∧ A = X ∪ U := by
  rcases m with rfl|⟨Y,y,Z,z,n,rfl⟩
  · exact (ne (p.eq a b l)).elim
  rcases mem_merge.mp b with rfl|⟨k,_⟩
  · obtain ⟨_,u⟩ := p.ne a
    rcases mem_union.mp (l u) with f|f
    · obtain rfl := p.unique a y u f
      exact ⟨_,z,n,rfl,rfl⟩
    obtain rfl := p.unique a z u f
    exact ⟨_,y,n.symm,merge_comm _ _ _,union_comm _ _⟩
  exact (ne (p.eq a k l)).elim

theorem Corridor.contact (h : Corridor E W P X Y S) (p : Parts V P)
    (w : Width E P) (wv : W ⊆ V) (sep : Separated W Q) (wq : Width E Q)
    (d : D ∈ comps E W) (m : Move P Q) (a : A ∈ Q) (xa : X ⊆ A)
    (b : B ∈ Q) (yb : Y ⊆ B) (ab : A ≠ B) (t : T ∈ Q) (st : S ⊆ T)
    (before : Disjoint D X) (after : (D ∩ A).Nonempty) (no : ¬ D ⊆ A) :
    B = Y ∧ T = S ∧ Only E Q B A ∧ D ⊆ A ∪ B := by
  have q := p.move m
  have g := h.grow sep a b t ab xa yb st p
  have ne : X ≠ A := by
    obtain ⟨_,k⟩ := after
    exact fun e => disjoint_left.mp before (mem_inter.mp k).1 (e.symm ▸ (mem_inter.mp k).2)
  obtain ⟨U,u,n,rfl,rfl⟩ := m.absorb p h.left a xa ne
  have keep {Z R} (z : Z ∈ P) (r : R ∈ merge P X U) (l : Z ⊆ R) (k : X ∪ U ≠ R) :
      R = Z := (p.eq z ((mem_merge.mp r).resolve_left k.symm).1 l).symm
  obtain rfl := keep h.right b yb ab
  obtain rfl := keep h.station t st g.xs
  have e := (g.exit q wq wv sep d after no).split.resolve_left
    (fun z => by obtain ⟨_,k⟩ := z.left;exact disjoint_left.mp before (mem_inter.mp k).1 (mem_inter.mp k).2)
  have bu : B ≠ U := by
    intro eq
    obtain ⟨_,v⟩ := p.ne u
    exact disjoint_left.mp (q.disj a b ab) (mem_union_right _ v) (eq.symm ▸ v)
  have only := Only.after w h.right h.left u n h.ne.symm bu
    (mem_redSet.mp h.adjacent).2.2 (h.by'.red (subset_union_right.trans g.bx.1) e.symm.link)
  refine ⟨rfl,rfl,only,?_⟩
  simpa [flat] using (g.closed wq only).contains q wv sep d (mem_insert_self _ _) after

end
end Lax715214Proofs
