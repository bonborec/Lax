import Lax715214Proofs.Passage

/-! Two branches cannot share an edge of the quotient if the first
branch has a passage through that edge. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

def DoublePass (E : Edges) (D T X Y : Vertices) :=
  Across E D X Y ∧ Across E T X Y ∧ Passage E D X Y

variable {E : Edges} {V W X Y Z U A B S D T : Vertices} {P Q L : Family}
    {H : History E V} {i : ℕ}

theorem DoublePass.symm (h : DoublePass E D T X Y) : DoublePass E D T Y X :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩

theorem DoublePass.child (p : Parts V P) (w : Width E P) (sep : Separated W P)
    (wv : W ⊆ V) (d : D ∈ comps E W) (t : T ∈ comps E W) (dt : D ≠ T)
    (a : A ∈ P) (b : B ∈ P) (ab : A ≠ B) (y : Y ∈ P)
    (dis : Disjoint (A ∪ B) Y) (h : DoublePass E D T (A ∪ B) Y)
    (bw : B ⊆ W) (edge : Across E D A Y) : DoublePass E D T A Y := by
  have dw := (comps_parts _ _).sub d
  obtain ⟨u,hu⟩ := h.1.symm.left
  have yw := sep y (mem_inter.mp hu).2 (dw (mem_inter.mp hu).1)
  have by' := broad_of_two d t dt yw h.1.symm.left h.2.1.symm.left
  obtain ⟨v,hv⟩ := edge.left
  have aw := sep a (mem_inter.mp hv).2 (dw (mem_inter.mp hv).1)
  have ay : A ≠ Y := fun e => disjoint_left.mp dis (mem_union_left B (mem_inter.mp hv).2)
    (e ▸ (mem_inter.mp hv).2)
  have ra := mem_redSet.mpr ⟨a,ay,by'.red aw edge.symm.link⟩
  have no : ¬ Link E B Y := by
    intro k
    obtain ⟨_,_,x,m,_,_,z,l,r⟩ := h.2.2
    have zw := dw (mem_sdiff.mp l).1
    obtain ⟨Z,g,f⟩ := p.cover (wv zw)
    have zy : Z ≠ Y := fun e => (mem_sdiff.mp l).2 (mem_union_right _ (e ▸ f))
    have za : Z ≠ A := fun e => (mem_sdiff.mp l).2 (mem_union_left _ (mem_union_left _ (e ▸ f)))
    have zb : Z ≠ B := fun e => (mem_sdiff.mp l).2 (mem_union_left _ (mem_union_right _ (e ▸ f)))
    have rz := mem_redSet.mpr ⟨g,zy,by'.red (sep g f zw) ⟨x,(mem_inter.mp m).2,z,f,r⟩⟩
    rcases by'.two w y rz ra za b bw k.symm with e|e|e
    · obtain ⟨_,h0,_⟩ := k
      exact disjoint_left.mp dis (mem_union_right _ h0) (e ▸ h0)
    · exact zb e.symm
    exact ab e.symm
  have et := h.2.1.split.resolve_right fun k => no k.link
  exact ⟨edge,et,h.2.2.shorten no (p.disj a b ab) dis⟩

theorem DoublePass.split (p : Parts V P) (w : Width E P) (sep : Separated W P)
    (wv : W ⊆ V) (d : D ∈ comps E W) (t : T ∈ comps E W) (dt : D ≠ T)
    (a : A ∈ P) (b : B ∈ P) (ab : A ≠ B) (y : Y ∈ P)
    (dis : Disjoint (A ∪ B) Y) (sub : A ∪ B ⊆ W) (h : DoublePass E D T (A ∪ B) Y) :
    ∃ Z ∈ P, Z ≠ Y ∧ DoublePass E D T Z Y := by
  rcases h.1.split with e|e
  · obtain ⟨_,m⟩ := e.left
    exact ⟨A,a,fun eq => disjoint_left.mp dis (mem_union_left _ (mem_inter.mp m).2)
      (eq ▸ (mem_inter.mp m).2), h.child p w sep wv d t dt a b ab y dis
        (subset_union_right.trans sub) e⟩
  obtain ⟨_,m⟩ := e.left
  have n : B ≠ Y := fun eq => disjoint_left.mp dis (mem_union_right _ (mem_inter.mp m).2)
    (eq ▸ (mem_inter.mp m).2)
  rw [union_comm A B] at dis sub h
  exact ⟨B,b,n,h.child p w sep wv d t dt b a ab.symm y dis (subset_union_right.trans sub) e⟩

theorem no_double_pass (H : History E V) (wv : W ⊆ V)
    (d : D ∈ comps E W) (t : T ∈ comps E W) (dt : D ≠ T)
    (sep : Separated W (H.part i)) (x : X ∈ H.part i) (y : Y ∈ H.part i)
    (ne : X ≠ Y) (h : DoublePass E D T X Y) : False := by
  induction i generalizing X Y with
  | zero =>
    obtain ⟨_,m⟩ := h.1.left
    have sub := sep x (mem_inter.mp m).2 ((comps_parts _ _).sub d (mem_inter.mp m).1)
    exact (broad_of_two d t dt sub h.1.left h.2.1.left).not_single (H.init ▸ x)
  | succ i ih =>
    have prev := sep.earlier (H.refines (Nat.le_succ i))
    have step {U Z} (u : U ∈ H.part (i+1)) (z : Z ∈ H.part (i+1))
        (n : U ≠ Z) (k : DoublePass E D T U Z) (z' : Z ∈ H.part i) : False := by
      obtain ⟨_,m⟩ := k.1.left
      have sub := sep u (mem_inter.mp m).2 ((comps_parts _ _).sub d (mem_inter.mp m).1)
      have dis := (H.parts _).disj u z n
      rcases H.move i with eq|⟨A,a,B,b,ab,eq⟩
      · exact ih prev (eq.symm ▸ u) z' n k
      rw [eq] at u
      rcases mem_merge.mp u with rfl|u
      · obtain ⟨_,g,f,r⟩ := k.split (H.parts i) (H.width i) prev wv d t dt a b ab z' dis sub
        exact ih prev g z' f r
      exact ih prev u.1 z' n k
    rcases H.move i with eq|⟨A,a,B,b,ab,eq⟩
    · exact step x y ne h (eq.symm ▸ y)
    by_cases v : Y ∈ H.part i
    · exact step x y ne h v
    apply step y x ne.symm h.symm
    rw [eq] at x y
    have k := (mem_merge.mp y).resolve_right (fun j => v j.1)
    exact ((mem_merge.mp x).resolve_left (fun j => ne (j.trans k.symm))).1

end
end Lax715214Proofs
