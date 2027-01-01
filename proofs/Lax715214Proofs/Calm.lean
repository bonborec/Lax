import Lax715214Proofs.Uniform

/-! Locating the first contraction that would disturb a waiting branch. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y A B S D T : Vertices} {P Q : Family} {x y : ℕ}

def Calm (E : Edges) (S T : Vertices) (P : Family) :=
  ∀ ⦃X⦄, X ∈ P → ∀ ⦃x⦄, x ∈ X → x ∈ S →
    X ⊆ S ∧ ∀ t ∈ T, ¬ Red E X {t}

theorem Calm.earlier (h : Calm E S T Q) (r : Refines P Q) : Calm E S T P := by
  intro X a x u s
  obtain ⟨Y,b,l⟩ := r a
  obtain ⟨sub,k⟩ := h b (l u) s
  exact ⟨l.trans sub,fun t m c => k t m (c.mono l (Subset.refl _))⟩

theorem calm_start (E : Edges) (S T V : Vertices) : Calm E S T (singles V) := by
  intro X a x u s
  obtain ⟨y,_,rfl⟩ := mem_image.mp a
  obtain rfl := mem_singleton.mp u
  refine ⟨singleton_subset_iff.mpr s,?_⟩
  intro t _
  simp [Red,Both]
  omega

theorem Calm.wait (h : Calm E S T P) (t : T ∈ comps E (V \ S))
    (z : Reach E (singles (V \ T)) P) : Reach E (singles V) (P ∪ singles T) := by
  have p := z.parts (singles_parts _)
  have w := wait_singles z (show Disjoint (V \ T) T from disjoint_sdiff_self_left) (by
    intro X a y b c
    obtain ⟨x,hx,v,hv,e⟩ := (red_iff.mp c).2
    obtain rfl := mem_singleton.mp hv
    have s := comp_nbhd t (mem_nbhd.mpr ⟨(mem_sdiff.mp (p.sub a hx)).1,
      (mem_sdiff.mp (p.sub a hx)).2,_,b,e⟩)
    exact (h a hx s).2 _ b c)
  rwa [sdiff_union_of_subset (((comps_parts _ _).sub t).trans sdiff_subset)] at w

def Disturbs (E : Edges) (S T A B : Vertices) :=
  ∃ x ∈ A, x ∈ S ∧ ∃ y ∈ B, y ∉ S ∨ ∃ t ∈ T, ink E x t ≠ ink E y t

theorem calm_join (h : Calm E S T P) (a : A ∈ P) (b : B ∈ P)
    (u : ¬ Disturbs E S T A B) (v : ¬ Disturbs E S T B A) :
    Calm E S T (merge P A B) := by
  have aux {X Y : Vertices} (m : X ∈ P) (k : ¬ Disturbs E S T X Y)
      {x} (hx : x ∈ X) (s : x ∈ S) :
      X ∪ Y ⊆ S ∧ ∀ t ∈ T, ¬ Red E (X ∪ Y) {t} := by
    obtain ⟨l,r⟩ := h m hx s
    refine ⟨union_subset l (fun y z => by_contra fun n => k ⟨x,hx,s,y,z,.inl n⟩),?_⟩
    intro t ht c
    have same (y) (hy : y ∈ X ∪ Y) : ink E x t = ink E y t := by
      rcases mem_union.mp hy with d|d
      · exact uniform (r _ ht) hx (mem_singleton_self _) d (mem_singleton_self _)
      exact by_contra fun n => k ⟨x,hx,s,y,d,.inr ⟨_,ht,n⟩⟩
    obtain ⟨⟨y,hy,i,hi,f⟩,⟨z,hz,j,hj,g⟩⟩ := red_iff.mp c
    rw [mem_singleton.mp hi] at f
    rw [mem_singleton.mp hj] at g
    have e := (same _ hy).symm.trans (same _ hz)
    rw [ink_zero.mpr f,ink_one.mpr g] at e
    contradiction
  intro X m x hx s
  rcases mem_merge.mp m with rfl|⟨z,_⟩
  · rcases mem_union.mp hx with l|l
    · exact aux a u l s
    rw [union_comm]
    exact aux b v l s
  exact h z hx s

theorem History.disruption (H : History E V) (full : H.Full)
    (sv : S ⊆ V) (ns : S.Nonempty) (nv : (V \ S).Nonempty) (T : Vertices) :
    ∃ i, Calm E S T (H.part i) ∧ ∃ A ∈ H.part i, ∃ B ∈ H.part i,
      A ≠ B ∧ H.part (i+1) = merge (H.part i) A B ∧ Disturbs E S T A B := by
  obtain ⟨x,hx⟩ := ns
  obtain ⟨y,hy⟩ := nv
  have bad : ∃ i, ¬ Calm E S T (H.part i) := by
    refine ⟨H.len,fun h => ?_⟩
    obtain ⟨A,a,m⟩ := (H.parts H.len).cover (sv hx)
    obtain ⟨B,b,n⟩ := (H.parts H.len).cover (mem_sdiff.mp hy).1
    have e := card_le_one.mp full A a B b
    exact (mem_sdiff.mp hy).2 ((h a m hx).1 (e.symm ▸ n))
  have bn := Nat.find_spec bad
  have pos : Nat.find bad ≠ 0 := by
    intro eq
    rw [eq,H.init] at bn
    exact bn (calm_start _ _ _ _)
  let i := Nat.find bad - 1
  have n : Nat.find bad = i+1 := by unfold i;omega
  have c : Calm E S T (H.part i) := by
    by_contra f
    have := Nat.find_min' bad f
    omega
  rw [n] at bn
  refine ⟨i,c,?_⟩
  rcases H.move i with e|⟨A,a,B,b,ne,e⟩
  · exact (bn (e ▸ c)).elim
  by_cases u : Disturbs E S T A B
  · exact ⟨_,a,_,b,ne,e,u⟩
  exact ⟨_,b,_,a,ne.symm,e.trans (merge_comm _ _ _),by_contra fun v =>
    bn (e.symm ▸ calm_join c a b u v)⟩

end
end Lax715214Proofs
