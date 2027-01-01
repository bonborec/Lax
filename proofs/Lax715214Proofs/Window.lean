import Lax715214Proofs.Pinned

/-! A choice of interval that works both with a permanently busy pin
and when a spare slot is available. Two separate groups of three
visits suffice. In the latter case the first spare slot certifies
homogeneity for the waiting branches and the second allows replay. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

structure Window (E : Edges) (W : Vertices) (P : ℕ → Vertices) (F : Family)
    (free : ℕ → Prop) (i t j : ℕ) : Prop where
  start : i ≤ t
  stop : t ≤ j
  donor : ∃ D ∈ F, Disjoint D (P i) ∧ D ⊆ P j
  clean : ∀ D ∈ comps E W, Partial D (P t) → Disjoint D (P i) ∧ D ⊆ P j
  slots : (free i ∧ free t) ∨ ∀ r, i ≤ r → r ≤ j → ¬ free r

variable {E : Edges} {V W D T X : Vertices} {F : Family} {P : ℕ → Vertices}
    {H : History E V} {a b c d i j t : ℕ} {free : ℕ → Prop}

theorem make_window (f : Follows H P) (wv : W ⊆ V) (sep : Separated W (H.part j))
    (sub : F ⊆ comps E W)
    (pins : ∀ r, i ≤ r → r ≤ j → ∃ S, Pinned E W (H.part r) (P r) S)
    (u : Visit P F a b D) (v : Visit P F c d T)
    (ia : i ≤ a) (bt : b ≤ t) (tc : t ≤ c) (dj : d ≤ j)
    (slots : (free i ∧ free t) ∨ ∀ r, i ≤ r → r ≤ j → ¬ free r) :
    Window E W P F free i t j := by
  have ab := u.lt
  have cd := v.lt
  refine ⟨by omega,by omega,⟨D,u.mem,u.apart.mono_right (f.2 ia),u.done.trans (f.2 (by omega))⟩,
    ?_,slots⟩
  intro X x m
  have left : Disjoint X (P a) := by
    by_contra n
    have le := u.no_overhang f wv (sep.earlier (H.refines (by omega))) (sub u.mem) x
      (fun r k l => pins r (by omega) (by omega)) (not_disjoint_iff_nonempty_inter.mp n)
    exact m.2 (le.trans (f.2 bt))
  have right := v.no_overhang f wv (sep.earlier (H.refines dj)) (sub v.mem) x
    (fun r k l => pins r (by omega) (by omega))
    (m.1.mono (inter_subset_inter (Subset.refl _) (f.2 tc)))
  exact ⟨left.mono_right (f.2 ia),right.trans (f.2 dj)⟩

theorem choose_window (f : Follows H P) (wv : W ⊆ V) (sep : Separated W (H.part j))
    (sub : F ⊆ comps E W)
    (pins : ∀ r, i ≤ r → r ≤ j → ∃ S, Pinned E W (H.part r) (P r) S)
    (visits : Visits P F j i 8) (free : ℕ → Prop) :
    ∃ a t b, i ≤ a ∧ b ≤ j ∧ Window E W P F free a t b := by
  obtain ⟨a,_,v₁,l⟩ := visits.split
  obtain ⟨b,_,v₂,l⟩ := l.split
  obtain ⟨c,_,v₃,l⟩ := l.split
  obtain ⟨d,_,v₄,l⟩ := l.split
  obtain ⟨e,_,v₅,l⟩ := l.split
  obtain ⟨g,_,v₆,l⟩ := l.split
  obtain ⟨h,_,v₇,l⟩ := l.split
  obtain ⟨k,_,v₈,l⟩ := l.split
  have := l.le
  have := v₁.lt
  have := v₂.lt
  have := v₃.lt
  have := v₄.lt
  have := v₅.lt
  have := v₆.lt
  have := v₇.lt
  have := v₈.lt
  by_cases first : ∃ r, i ≤ r ∧ r ≤ c ∧ free r
  · obtain ⟨r,ir,rc,fr⟩ := first
    by_cases second : ∃ t, d ≤ t ∧ t ≤ h ∧ free t
    · obtain ⟨t,dt,th,ft⟩ := second
      exact ⟨r,t,j,ir,le_rfl,make_window f wv sep sub
        (fun _ m => pins _ (ir.trans m)) v₄ v₈ rc dt th l.le (.inl ⟨fr,ft⟩)⟩
    push Not at second
    exact ⟨d,e,h,by omega,by omega,make_window f wv (sep.earlier (H.refines (by omega))) sub
      (fun _ _ _ => pins _ (by omega) (by omega)) v₅ v₇ le_rfl le_rfl (by omega) le_rfl (.inr second)⟩
  push Not at first
  exact ⟨i,a,c,le_rfl,by omega,make_window f wv (sep.earlier (H.refines (by omega))) sub
    (fun r m _ => pins r m (by omega)) v₁ v₃ le_rfl le_rfl (by omega) le_rfl (.inr first)⟩

end
end Lax715214Proofs
