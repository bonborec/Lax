import Lax715214Proofs.Addition

/-! A credit is an upper bound on the number of red neighbors among
hidden blocks. At a mixed block the bound must be exact. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

structure Credit (E : Edges) (Q : Family) (X A : Vertices) (c : Vertices → ℕ) : Prop where
  zero : c ∅ = 0
  empty : hidden Q X A = ∅ → ∀ K, c K = 0
  low : ∀ T ∈ near Q A, (redSet E (hidden Q X A) T).card ≤ c (T ∩ A)
  high : ∀ T ∈ near Q A, c (T ∩ A) + (redSet E Q T).card ≤
    2 + (redSet E (hidden Q X A) T).card
  mixed : ∀ T ∈ near Q A, ¬T ⊆ X → c (T ∩ A) = (redSet E (hidden Q X A) T).card

def budget (E : Edges) (Q : Family) (X A K : Vertices) : ℕ :=
  let T := piece Q K
  if K = ∅ ∨ hidden Q X A = ∅ then 0 else
    (redSet E (hidden Q X A) T).card + if T ⊆ X then 2 - (redSet E Q T).card else 0

def pooled (A B : Vertices) (c d : Vertices → ℕ) (K : Vertices) :=
  c (K ∩ A) + d (K ∩ B)

variable {c d : Vertices → ℕ}

theorem budget_eq (p : Parts V Q) (t : T ∈ near Q A) (E : Edges) (X : Vertices) :
    budget E Q X A (T ∩ A) =
      (redSet E (hidden Q X A) T).card +
      if T ⊆ X ∧ (hidden Q X A).Nonempty then 2 - (redSet E Q T).card else 0 := by
  unfold budget
  dsimp only
  rw [p.piece_key t]
  have ne := (mem_near.mp t).2.ne_empty
  by_cases z : hidden Q X A = ∅
  · simp [z,redSet]
  simp [ne,z,nonempty_iff_ne_empty]

theorem budget_ok (p : Parts V Q) (w : Width E Q) (X A : Vertices) :
    Credit E Q X A (budget E Q X A) := by
  refine ⟨by simp [budget],fun e K => by simp [budget,e],?_,?_,?_⟩
  · intro T t; rw [budget_eq p t]; omega
  · intro T t
    have := w (mem_near.mp t).1
    rw [budget_eq p t]
    split <;> omega
  · intro T t n;rw [budget_eq p t];simp [n]

theorem Credit.le (h : Credit E Q X A c) (t : T ∈ near Q A) : c (T ∩ A) ≤ 2 := by
  have := h.high T t
  have := card_le_card (red_mono_set E T (hidden_subset Q X A))
  omega

theorem Credit.limit (h : Credit E Q X A c) (k : K ∈ insert (∅ : Vertices) (restrict Q A)) :
    c K ≤ 2 := by
  rcases mem_insert.mp k with rfl|a
  · rw [h.zero];decide
  obtain ⟨T,t,rfl⟩ := key_near a
  exact h.le t

theorem Credit.off (h : Credit E Q X A c) (d : Disjoint T A) : c (T ∩ A) = 0 := by
  rw [disjoint_iff_inter_eq_empty.mp d,h.zero]

theorem pooled_eq (A B T : Vertices) (c d : Vertices → ℕ) :
    pooled A B c d (T ∩ (A ∪ B)) = c (T ∩ A) + d (T ∩ B) := by
  rw [pooled,key_inter _ subset_union_left,key_inter _ subset_union_right]

theorem Credit.portion (h : Credit E Q X A c) (m : Marked Q X A) (clean : Clean E Q X A)
    (dis : Disjoint X B) (t : T ∈ near Q (A ∪ B)) (tx : ¬T ⊆ X) :
    c (T ∩ A) = (redSet E (hidden Q X A) T).card := by
  rcases near_or_far (mem_near.mp t).1 X with a|f
  · exact h.mixed _ ((m.meets dis t).mpr (mem_near.mp a).2) tx
  rw [h.off ((mem_far.mp f).2.mono_right m.sub),
    red_none (fun _ z r => clean _ z _ f r.symm),card_empty]

theorem Credit.pool (h : Credit E Q X A c) (k : Credit E Q Y B d) (w : Width E Q)
    (m : Marked Q X A) (n : Marked Q Y B) (dis : Disjoint X Y)
    (u : Clean E Q X A) (v : Clean E Q Y B) :
    Credit E Q (X ∪ Y) (A ∪ B) (pooled A B c d) := by
  have eq {T} (t : T ∈ near Q (A ∪ B)) (tx : ¬T ⊆ X) (ty : ¬T ⊆ Y) :
      pooled A B c d (T ∩ (A ∪ B)) = (redSet E (hidden Q (X ∪ Y) (A ∪ B)) T).card := by
    rw [pooled_eq,m.hidden_union n dis,red_card_union _ (m.hidden_disj dis B),
      h.portion m u (dis.mono_right n.sub) t tx,
      k.portion n v (dis.symm.mono_right m.sub) (T := T) (B := A) (by rw [union_comm];exact t) ty]
  have both {T} (t : T ∈ near Q (A ∪ B)) :
      (redSet E (hidden Q (X ∪ Y) (A ∪ B)) T).card ≤ pooled A B c d (T ∩ (A ∪ B)) ∧
      pooled A B c d (T ∩ (A ∪ B)) + (redSet E Q T).card ≤
        2 + (redSet E (hidden Q (X ∪ Y) (A ∪ B)) T).card := by
    have tr := (mem_near.mp t).1
    have z := (mem_near.mp t).2
    by_cases tx : T ⊆ X
    · have f := mem_far.mpr ⟨tr,dis.mono_left tx⟩
      have ta : T ∈ near Q A := by
        obtain ⟨x,hx⟩ := z
        obtain ⟨xt,xa⟩ := mem_inter.mp hx
        exact mem_near.mpr ⟨tr,x,mem_inter.mpr ⟨xt,(mem_union.mp xa).resolve_right
          (fun xb => disjoint_left.mp dis (tx xt) (n.sub xb))⟩⟩
      rw [pooled_eq,m.hidden_union n dis,red_card_union _ (m.hidden_disj dis B),
        k.off (dis.mono tx n.sub),red_none (fun _ z r => v _ z _ f r.symm),
        card_empty,Nat.add_zero,Nat.add_zero]
      exact ⟨h.low _ ta,h.high _ ta⟩
    by_cases ty : T ⊆ Y
    · have f := mem_far.mpr ⟨tr,dis.symm.mono_left ty⟩
      have tb : T ∈ near Q B := by
        obtain ⟨x,hx⟩ := z
        obtain ⟨xt,xa⟩ := mem_inter.mp hx
        exact mem_near.mpr ⟨tr,x,mem_inter.mpr ⟨xt,(mem_union.mp xa).resolve_left
          (fun xa => disjoint_left.mp dis (m.sub xa) (ty xt))⟩⟩
      rw [pooled_eq,m.hidden_union n dis,red_card_union _ (m.hidden_disj dis B),
        h.off (dis.symm.mono ty m.sub),red_none (fun _ z r => u _ z _ f r.symm),
        card_empty,Nat.zero_add,Nat.zero_add]
      exact ⟨k.low _ tb,k.high _ tb⟩
    rw [eq t tx ty]
    have := w tr
    omega
  refine ⟨by simp [pooled,h.zero,k.zero],?_,fun _ t => (both t).1,fun _ t => (both t).2,?_⟩
  · intro e K
    rw [m.hidden_union n dis,union_eq_empty] at e
    simp [pooled,h.empty e.1,k.empty e.2]
  exact fun T t z => eq t (fun l => z (l.trans subset_union_left))
    (fun l => z (l.trans subset_union_right))

theorem record_add (p : Parts V Q) (sub : X ∪ Y ⊆ V) (dis : Disjoint X Y)
    (m : Marked Q X A) (n : Marked Q Y B)
    (u : Clean E Q X A) (v : Clean E Q Y B) (L : Edges) (c d : Vertices → ℕ) :
    AddFrame E V X Y A B (record E L V X A Q c) (record E L V Y B Q d)
      (record E L V (X ∪ Y) (A ∪ B) Q (pooled A B c d)) := by
  let f := record E L V X A Q c
  let g := record E L V Y B Q d
  let h := record E L V (X ∪ Y) (A ∪ B) Q (pooled A B c d)
  have s : Joint E L V V X Y A B Q f g h :=
    ⟨p,sub,dis,m,n,record_view _ _ _ _ _ _ _,record_view _ _ _ _ _ _ _,rfl⟩
  have out : Outside E V (X ∪ Y) Q h := record_outside _ _ _ _ _ _ _
  have rev : Outside E V (Y ∪ X) Q h := by rw [union_comm];exact out
  refine ⟨p.project ((union_subset_union m.sub n.sub).trans sub),
    restrict_restrict _ subset_union_left,restrict_restrict _ subset_union_right,
    s.combine.mpr (record_view _ _ _ _ _ _ _),
    (s.expectations out).mpr (record_outside _ _ _ _ _ _ _),
    (s.swap.expectations rev).mpr (record_outside _ _ _ _ _ _ _),
    s.apart out u,s.swap.apart rev v,?_⟩
  intro K k
  have l := addr_of_key (f := h) k
  rw [record_room E L V _ c (s.addr l),record_room E L V _ d (s.swap.addr l),
    record_room E L V _ _ l]
  exact le_rfl

end
end Lax715214Proofs
