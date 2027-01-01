import Lax715214Proofs.Triad

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B M D T : Vertices} {P Q L : Family}
    {H : History E V} {i : ℕ}

theorem Triad.child_ne (p : Parts V P) (a : A ∈ P) (b : B ∈ P)
    (h : Triad E W (merge P A B) D T X (A ∪ B) Y) : X ≠ A ∧ X ≠ B := by
  have dis := (p.merge a b).disj h.left h.mid h.xm
  obtain ⟨_,m⟩ := p.ne a
  obtain ⟨_,n⟩ := p.ne b
  exact ⟨fun e => disjoint_right.mp dis (mem_union_left B m) (e.symm ▸ m),
    fun e => disjoint_right.mp dis (mem_union_right A n) (e.symm ▸ n)⟩

theorem Triad.spare (p : Parts V P) (w : Width E P) (a : A ∈ P) (b : B ∈ P) (ab : A ≠ B)
    (x : X ∈ P) (h : Triad E W (merge P A B) D T X (A ∪ B) Y)
    (l : Link E X A) (r : Link E X B) : Only E (merge P A B) X (A ∪ B) :=
  Only.after w x a b ab (h.child_ne p a b).1 (h.child_ne p a b).2
    (h.bx.red (subset_union_left.trans h.bm.1) l) (h.bx.red (subset_union_right.trans h.bm.1) r)

theorem Triad.one_child (H : History E V) (wv : W ⊆ V) (sep : Separated W (H.part i))
    (d : D ∈ comps E W) (t : T ∈ comps E W) (dt : D ≠ T)
    (a : A ∈ H.part i) (b : B ∈ H.part i) (ab : A ≠ B) (x : X ∈ H.part i) (y : Y ∈ H.part i)
    (h : Triad E W (merge (H.part i) A B) D T X (A ∪ B) Y) (no : ¬ Link E X B) :
    Triad E W (H.part i) D T X A Y := by
  have p := H.parts i
  have q := p.merge a b
  have f := (h.first.edge.symm.split.resolve_right fun m => no m.symm.link).symm
  have g := (h.second.edge.symm.split.resolve_right fun m => no m.symm.link).symm
  have xa := (h.child_ne p a b).1
  have ya := (h.symm.child_ne p a b).1
  have s := broad_of_two d t dt (subset_union_left.trans h.bm.1) f.symm.left g.symm.left
  by_cases k : Link E Y A
  · have rx := mem_redSet.mpr ⟨x,xa,s.red h.bx.1 f.symm.link⟩
    have ry := mem_redSet.mpr ⟨y,ya,s.red h.by'.1 k.symm⟩
    have z : ¬ Link E A B := by
      intro l
      have rb := mem_redSet.mpr ⟨b,ab.symm,s.red (subset_union_right.trans h.bm.1) l⟩
      exact ((H.width i).two a rx ry h.xy rb).elim (h.child_ne p a b).2.symm
        (h.symm.child_ne p a b).2.symm
    exact Triad.make sep d t dt x a y xa ya h.xy (h.first.retain no z) (h.second.retain no z)
  have dx := q.disj h.mid h.left h.xm.symm
  have dy := q.disj h.mid h.right h.ym.symm
  obtain ⟨u,v⟩ := h.first.through dx dy no k
  exact (no_double_pass H wv d t dt sep a b ab ⟨u,(h.second.through dx dy no k).1,v⟩).elim

def Found (H : History E V) (W D T : Vertices) (i : ℕ) :=
  ∃ X M Y, Triad E W (H.part i) D T X M Y

theorem Triad.mid_split (H : History E V) (wv : W ⊆ V) (sep : Separated W (H.part i))
    (d : D ∈ comps E W) (t : T ∈ comps E W) (dt : D ≠ T)
    (a : A ∈ H.part i) (b : B ∈ H.part i) (ab : A ≠ B) (x : X ∈ H.part i) (y : Y ∈ H.part i)
    (h : Triad E W (merge (H.part i) A B) D T X (A ∪ B) Y) :
    Found H W D T i ∨ (Only E (merge (H.part i) A B) X (A ∪ B) ∧
      Only E (merge (H.part i) A B) Y (A ∪ B)) := by
  have alt : Triad E W (merge (H.part i) B A) D T X (B ∪ A) Y := by
    rwa [merge_comm,union_comm B A]
  by_cases xb : Link E X B
  · by_cases xa : Link E X A
    · by_cases yb : Link E Y B
      · by_cases ya : Link E Y A
        · exact .inr ⟨h.spare (H.parts i) (H.width i) a b ab x xa xb,
            h.symm.spare (H.parts i) (H.width i) a b ab y ya yb⟩
        exact .inl ⟨_,_,_,(alt.symm.one_child H wv sep d t dt b a ab.symm y x ya).symm⟩
      exact .inl ⟨_,_,_,(h.symm.one_child H wv sep d t dt a b ab y x yb).symm⟩
    exact .inl ⟨_,_,_,alt.one_child H wv sep d t dt b a ab.symm x y xa⟩
  exact .inl ⟨_,_,_,h.one_child H wv sep d t dt a b ab x y xb⟩

end
end Lax715214Proofs
