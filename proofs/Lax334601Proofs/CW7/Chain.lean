import Lax334601Proofs.CW7.Glue

/-!
Constraints inherited from the part of a partition tree above a node, and
chains of nodes along one path of the tree. A chain records, from a lower
node up to a higher one, the presence sets, the labels and the arriving
operand of every union on the path.
-/

namespace Lax334601Proofs.CW7

set_option autoImplicit false

variable {V : Type} {L : Type} {E : Rel V} {P : V → Prop} {l : V → L}

/-- Two vertices on one label agree on every vertex that is still outside. -/
def Persist (E : Rel V) (P : V → Prop) (l : V → L) : Prop :=
  ∀ ⦃x y z⦄, P x → P y → l x = l y → ¬ P z → E x z → E y z

theorem Persist.ne (h : Persist E P l) {x y z : V} (hx : P x) (hy : P y) (hz : ¬ P z)
    (e : E x z) (n : ¬ E y z) : l x ≠ l y :=
  fun eq => n (h hx hy eq hz e)

theorem Persist.top : Persist E (fun _ => True) l :=
  fun _ _ _ _ _ _ hz _ => (hz trivial).elim

theorem Persist.map {l' : V → L} (h : Persist E P l') (r : Refines P l l') : Persist E P l :=
  fun _ _ _ hx hy e hz exz => h hx hy (r hx hy e) hz exz

theorem Persist.fork {s : V → Bool} (h : Persist E P l) (c : Cross E P l s) (b : Bool) :
    Persist E (fun x => P x ∧ s x = b) l := by
  intro x y z hx hy e hz exz
  by_cases pz : P z
  · have sz : s x ≠ s z := by
      rw [hx.2]
      exact fun q => hz ⟨pz, q.symm⟩
    exact (c hx.1 pz exz sz).2 hy.1 pz e.symm rfl
  · exact h hx.1 hy.1 e pz exz

/-- A path of nodes `0, …, m` from a lower node up to a higher one. At step `t` the
operand `Q t` arrives; at a relabeling step nothing arrives. -/
structure Chain (E : Rel V) (L : Type) where
  m : ℕ
  P : ℕ → V → Prop
  Q : ℕ → V → Prop
  l : ℕ → V → L
  persist : ∀ t ≤ m, Persist E (P t) (l t)
  grow : ∀ t < m, ∀ x, P (t + 1) x ↔ P t x ∨ Q t x
  disj : ∀ t < m, ∀ x, P t x → ¬ Q t x
  merge : ∀ t < m, Refines (P t) (l t) (l (t + 1))
  keep : ∀ t < m, ∀ y, Q t y → ∀ x, P t x → l (t + 1) x = l t x
  cross : ∀ t < m, ∀ ⦃x y⦄, P t x → Q t y → E x y → l (t + 1) x ≠ l (t + 1) y ∧
    ∀ ⦃a b⦄, P (t + 1) a → P (t + 1) b → l (t + 1) a = l (t + 1) x →
      l (t + 1) b = l (t + 1) y → E a b
  tree : ∀ t < m, Tree E (Q t) (l (t + 1))

namespace Chain

/-- The chain consisting of one node. -/
def base (P : V → Prop) (l : V → L) (h : Persist E P l) : Chain E L where
  m := 0
  P _ := P
  Q _ := fun _ => False
  l _ := l
  persist _ _ := h
  grow _ h := absurd h (Nat.not_lt_zero _)
  disj _ h := absurd h (Nat.not_lt_zero _)
  merge _ h := absurd h (Nat.not_lt_zero _)
  keep _ h := absurd h (Nat.not_lt_zero _)
  cross _ h := absurd h (Nat.not_lt_zero _)
  tree _ h := absurd h (Nat.not_lt_zero _)

/-- Extending a chain by one step at the top. -/
def snoc (c : Chain E L) (P' Q' : V → Prop) (l' : V → L) (persist' : Persist E P' l')
    (grow' : ∀ x, P' x ↔ c.P c.m x ∨ Q' x) (disj' : ∀ x, c.P c.m x → ¬ Q' x)
    (merge' : Refines (c.P c.m) (c.l c.m) l')
    (keep' : ∀ y, Q' y → ∀ x, c.P c.m x → l' x = c.l c.m x)
    (cross' : ∀ ⦃x y⦄, c.P c.m x → Q' y → E x y → l' x ≠ l' y ∧
      ∀ ⦃a b⦄, P' a → P' b → l' a = l' x → l' b = l' y → E a b)
    (tree' : Tree E Q' l') : Chain E L where
  m := c.m + 1
  P t := if t ≤ c.m then c.P t else P'
  Q t := if t < c.m then c.Q t else Q'
  l t := if t ≤ c.m then c.l t else l'
  persist t ht := by
    by_cases h : t ≤ c.m
    · simp only [h, if_true]; exact c.persist t h
    · simp only [h, if_false]; exact persist'
  grow t ht x := by
    by_cases h : t < c.m
    · simp only [show t + 1 ≤ c.m by omega, show t ≤ c.m by omega, h, if_true]
      exact c.grow t h x
    · have e : t = c.m := by omega
      subst e
      simp only [show ¬ c.m + 1 ≤ c.m by omega, le_refl, lt_irrefl, if_true, if_false]
      exact grow' x
  disj t ht x := by
    by_cases h : t < c.m
    · simp only [show t ≤ c.m by omega, h, if_true]
      exact c.disj t h x
    · have e : t = c.m := by omega
      subst e
      simp only [le_refl, lt_irrefl, if_true, if_false]
      exact disj' x
  merge t ht := by
    by_cases h : t < c.m
    · simp only [show t + 1 ≤ c.m by omega, show t ≤ c.m by omega, if_true]
      exact c.merge t h
    · have e : t = c.m := by omega
      subst e
      simp only [show ¬ c.m + 1 ≤ c.m by omega, le_refl, if_true, if_false]
      exact merge'
  keep t ht y hy x hx := by
    by_cases h : t < c.m
    · simp only [show t + 1 ≤ c.m by omega, show t ≤ c.m by omega, h, if_true] at hy hx ⊢
      exact c.keep t h y hy x hx
    · have e : t = c.m := by omega
      subst e
      simp only [show ¬ c.m + 1 ≤ c.m by omega, le_refl, lt_irrefl, if_true, if_false]
        at hy hx ⊢
      exact keep' y hy x hx
  cross t ht x y hx hy e := by
    by_cases h : t < c.m
    · simp only [show t + 1 ≤ c.m by omega, show t ≤ c.m by omega, h, if_true] at hx hy ⊢
      exact c.cross t h hx hy e
    · have e' : t = c.m := by omega
      subst e'
      simp only [show ¬ c.m + 1 ≤ c.m by omega, le_refl, lt_irrefl, if_true, if_false]
        at hx hy ⊢
      exact cross' hx hy e
  tree t ht := by
    by_cases h : t < c.m
    · simp only [show t + 1 ≤ c.m by omega, h, if_true]
      exact c.tree t h
    · have e : t = c.m := by omega
      subst e
      simp only [show ¬ c.m + 1 ≤ c.m by omega, lt_irrefl, if_false]
      exact tree'

theorem snoc_P_top (c : Chain E L) {P' Q' l' p g d r k x t} :
    (c.snoc P' Q' l' p g d r k x t).P (c.m + 1) = P' := by
  simp [snoc]

theorem snoc_l_top (c : Chain E L) {P' Q' l' p g d r k x t} :
    (c.snoc P' Q' l' p g d r k x t).l (c.m + 1) = l' := by
  simp [snoc]

theorem snoc_P_zero (c : Chain E L) {P' Q' l' p g d r k x t} :
    (c.snoc P' Q' l' p g d r k x t).P 0 = c.P 0 := by
  simp [snoc]

theorem snoc_l_zero (c : Chain E L) {P' Q' l' p g d r k x t} :
    (c.snoc P' Q' l' p g d r k x t).l 0 = c.l 0 := by
  simp [snoc]

variable (c : Chain E L)

theorem mono {s t : ℕ} (hst : s ≤ t) (ht : t ≤ c.m) {x : V} (hx : c.P s x) : c.P t x := by
  induction t, hst using Nat.le_induction with
  | base => exact hx
  | succ t _ ih => exact (c.grow t (by omega) x).mpr (.inl (ih (by omega)))

theorem absent {s t : ℕ} (hst : s ≤ t) (ht : t ≤ c.m) {x : V} (hx : ¬ c.P t x) : ¬ c.P s x :=
  fun h => hx (c.mono hst ht h)

theorem refine {s t : ℕ} (hst : s ≤ t) (ht : t ≤ c.m) {x y : V} (hx : c.P s x) (hy : c.P s y)
    (e : c.l s x = c.l s y) : c.l t x = c.l t y := by
  induction t, hst using Nat.le_induction with
  | base => exact e
  | succ t hs ih =>
    exact c.merge t (by omega) (c.mono hs (by omega) hx) (c.mono hs (by omega) hy) (ih (by omega))

theorem sep {t : ℕ} (ht : t ≤ c.m) {x y z : V} (hx : c.P t x) (hy : c.P t y) (hz : ¬ c.P t z)
    (e : E x z) (n : ¬ E y z) : c.l t x ≠ c.l t y :=
  (c.persist t ht).ne hx hy hz e n

theorem arrive {t : ℕ} (ht : t < c.m) {x : V} (hx : c.P (t + 1) x) : c.P t x ∨ c.Q t x :=
  (c.grow t ht x).mp hx

theorem old_succ {t : ℕ} (ht : t < c.m) {x : V} (hx : c.P t x) : c.P (t + 1) x :=
  (c.grow t ht x).mpr (.inl hx)

theorem new_succ {t : ℕ} (ht : t < c.m) {x : V} (hx : c.Q t x) : c.P (t + 1) x :=
  (c.grow t ht x).mpr (.inr hx)

theorem join {t : ℕ} (ht : t < c.m) {x y a b : V} (hx : c.P t x) (hy : c.Q t y) (e : E x y)
    (ha : c.P (t + 1) a) (hb : c.P (t + 1) b) (ea : c.l (t + 1) a = c.l (t + 1) x)
    (eb : c.l (t + 1) b = c.l (t + 1) y) : E a b :=
  (c.cross t ht hx hy e).2 ha hb ea eb

theorem cross_ne {t : ℕ} (ht : t < c.m) {x y : V} (hx : c.P t x) (hy : c.Q t y) (e : E x y) :
    c.l (t + 1) x ≠ c.l (t + 1) y :=
  (c.cross t ht hx hy e).1

theorem kept {t : ℕ} (ht : t < c.m) {y x : V} (hy : c.Q t y) (hx : c.P t x) :
    c.l (t + 1) x = c.l t x :=
  c.keep t ht y hy x hx

end Chain

/-- Descending a partition tree from a node with a property `G` to a lowest node with
`G`, recording the path as a chain. The lowest node is a union whose two operands
fail `G`. -/
theorem descend (G : (V → Prop) → Prop)
    (hleaf : ∀ P : V → Prop, (∀ ⦃x y⦄, P x → P y → x = y) → ¬ G P) :
    ∀ {P : V → Prop} {l : V → L}, Tree E P l → Persist E P l → G P →
    ∃ c : Chain E L, c.P c.m = P ∧ c.l c.m = l ∧ G (c.P 0) ∧
      ∃ s : V → Bool, (∀ b, ¬ G (fun x => c.P 0 x ∧ s x = b)) ∧
        (∀ b, Persist E (fun x => c.P 0 x ∧ s x = b) (c.l 0)) ∧ Tree E (c.P 0) (c.l 0) := by
  intro P l t
  induction t with
  | leaf P l h => exact fun _ g => (hleaf P h g).elim
  | @map P l t l' r ih =>
    intro hp g
    obtain ⟨c, cP, cl, g0, s, sg, sp, tc⟩ := ih (hp.map r) g
    refine ⟨c.snoc P (fun _ => False) l' hp (fun x => ?_) (fun _ _ q => q)
      (by rw [cP, cl]; exact r) (fun _ q => q.elim) (fun _ _ _ q => q.elim) (.leaf _ _ ?_),
      Chain.snoc_P_top c, Chain.snoc_l_top c,
      by rw [Chain.snoc_P_zero]; exact g0, s, ?_, ?_⟩
    · rw [cP]; simp
    · exact fun _ _ q => q.elim
    · simpa [Chain.snoc_P_zero] using sg
    · refine ⟨?_, ?_⟩
      · simpa [Chain.snoc_P_zero, Chain.snoc_l_zero] using sp
      · simpa [Chain.snoc_P_zero, Chain.snoc_l_zero] using tc
  | fork P l s h t ih =>
    intro hp g
    by_cases ex : ∃ b, G (fun x => P x ∧ s x = b)
    · obtain ⟨b, gb⟩ := ex
      obtain ⟨c, cP, cl, g0, s', sg, sp, tc⟩ := ih b (hp.fork h b) gb
      refine ⟨c.snoc P (fun x => P x ∧ s x = !b) l hp ?_ ?_ ?_ ?_ ?_ ?_,
        Chain.snoc_P_top c, Chain.snoc_l_top c,
        by rw [Chain.snoc_P_zero]; exact g0, s', ?_, ?_⟩
      · intro x
        rw [cP]
        cases hb : s x <;> cases b <;> simp [hb]
      · intro x hx hq
        rw [cP] at hx
        rw [hx.2] at hq
        cases b <;> simp at hq
      · rw [cP, cl]; exact fun _ _ _ _ e => e
      · intro _ _ x _; rw [cl]
      · intro x y hx hy e
        rw [cP] at hx
        have ne : s x ≠ s y := by rw [hx.2, hy.2]; cases b <;> decide
        exact h hx.1 hy.1 e ne
      · exact t (!b)
      · simpa [Chain.snoc_P_zero] using sg
      · refine ⟨?_, ?_⟩
        · simpa [Chain.snoc_P_zero, Chain.snoc_l_zero] using sp
        · simpa [Chain.snoc_P_zero, Chain.snoc_l_zero] using tc
    · push Not at ex
      exact ⟨Chain.base P l hp, rfl, rfl, g, s, ex, hp.fork h, .fork P l s h t⟩

end Lax334601Proofs.CW7
