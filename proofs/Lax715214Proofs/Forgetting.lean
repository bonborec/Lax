import Lax715214Proofs.DropCount

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

def Hide (E : Edges) (B : Vertices) (f g : Frame) :=
  Forget B f g ∧ Release E B f g ∧ Pay E B f g

theorem Parts.marked (p : Parts V P) (a : A ⊆ V) : Marked P V A :=
  ⟨a,fun t => p.sub (mem_hidden.mp t).1⟩

theorem inside_self (p : Parts X P) (ax : A ⊆ X) :
    View E L V X A P f ↔ Inside E L V X A P f :=
  (view_iff p Subset.rfl (p.marked ax)).trans (by rw [p.restrict_self])

theorem Hide.sound (z : Hide E B f g) (xv : X ⊆ V) (ax : A ⊆ X)
    (ba : B ⊆ A) (u : Real E L V X A P f) : Real E L V X B P g := by
  obtain ⟨forget,rel,pay⟩ := z
  have v := (inside_self u.parts ax).mpr u.inside
  have w := (forget_iff u.parts Subset.rfl (u.parts.marked (ba.trans ax)) ax ba v).mp forget
  have l := (inside_self u.parts (ba.trans ax)).mp w
  refine ⟨u.parts,l,?_⟩
  intro Q p eq m o
  have ma := m.more ba ax
  have a := (view_iff p xv ma).mpr (eq.symm ▸ u.inside)
  have b := (view_iff p xv m).mpr (eq.symm ▸ l)
  have op := rel.outside p xv m ax ba a b o
  obtain ⟨s,t⟩ := (pay_iff p m ax ba a op).mp pay
  have orig := u.sound Q p eq ma op
  refine ⟨?_,?_,?_⟩
  · intro T h
    rw [hidden_add_drop ax ba] at h
    rcases mem_union.mp h with k|k
    · exact orig.uniform _ k
    exact fun _ hx => rel.uniform p m ax ba a o k hx
  · intro T h
    rw [hidden_add_drop ax ba] at h
    rcases mem_union.mp h with k|k
    · exact orig.degree _ k
    rw [count_visible E Q X A T ax]
    exact (Nat.add_le_add_right (orig.room _ (mem_far.mp k).1) _).trans (t T k)
  intro T h
  rw [hidden_add_drop ax ba,red_card_union _ (drop_disj _ _ _ _)]
  exact (Nat.add_le_add_right (orig.room T (near_mono Q ba h)) _).trans (s T h)

theorem Credit.settle {c : Vertices → ℕ} (a : Credit E Q X A c) (p : Parts V Q)
    (ax : A ⊆ X) (ba : B ⊆ A) (L : Edges) :
    Settle E Q A B (record E L V X A Q c) (record E L V X B Q (budget E Q X B)) := by
  constructor
  · intro T t
    have u := near_mono Q ba t
    rw [record_room _ _ _ _ _ (mem_insert_of_mem (near_key u)),
      record_room _ _ _ _ _ (mem_insert_of_mem (near_key t)),budget_eq p t]
    have count : (redSet E (hidden Q X B) T).card = (redSet E (hidden Q X A) T).card +
        (redSet E (hidden Q A B) T).card := by
      rw [hidden_add_drop ax ba,red_card_union _ (drop_disj _ _ _ _)]
    by_cases h : T ⊆ X
    · by_cases ne : (hidden Q X B).Nonempty
      · rw [if_pos ⟨h,ne⟩]
        have := a.high T u
        omega
      have eq := not_nonempty_iff_eq_empty.mp ne
      rw [hidden_add_drop ax ba,union_eq_empty] at eq
      rw [a.empty eq.1]
      omega
    rw [a.mixed T u h]
    omega
  intro T t
  have u := (mem_far.mp t).1
  rw [record_room _ _ _ _ _ (mem_insert_of_mem (near_key u))]
  have l := a.high _ u
  have r := card_le_card (red_mono_set E T (near_subset Q X))
  rw [count_visible E Q X A T ax] at r
  omega

theorem record_hide {c : Vertices → ℕ} (a : Credit E Q X A c) (p : Parts V Q)
    (xv : X ⊆ V) (m : Marked Q X B) (ax : A ⊆ X)
    (ba : B ⊆ A) (u : Clean E Q X B) (L : Edges) :
    Hide E B (record E L V X A Q c) (record E L V X B Q (budget E Q X B)) := by
  have v := record_view E L V X A Q c
  have r := record_view E L V X B Q (budget E Q X B)
  have o := record_outside E L V X A Q c
  exact ⟨(forget_iff p xv m ax ba v).mpr r,
    release p xv m ax ba v r o (record_outside _ _ _ _ _ _ _) u,
    (pay_iff p m ax ba v o).mpr (a.settle p ax ba L)⟩

end
end Lax715214Proofs
