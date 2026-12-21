import Lax334601Proofs.Expression

namespace Lax334601Proofs.History

set_option genSizeOfSpec false
set_option genInjectivity false

open Lax271696.CliqueExpr Expression

variable {n : ℕ} {a b c : Expr n 17} {G : SimpleGraph (Fin n)}

/-- The two relevant properties of moving from a child to its parent. -/
structure Step (b c : Expr n 17) : Prop where
  moves : ∀ i, ∃ j, ∀ x ∈ cls b i, x ∈ cls c j
  missing : ∀ {x y}, x ∈ verts b → y ∉ verts b → ¬ (graph c).Adj x y

theorem Step.left (h : Valid (.union b c)) : Step b (.union b c) where
  moves i := ⟨i,fun x hx => by simp [cls,hx]⟩
  missing := by
    rintro x y hx hy (hb|hc)
    · exact hy (support b hb).2
    · exact separate h hx (support c hc).1

theorem Step.right (h : Valid (.union b c)) : Step c (.union b c) where
  moves i := ⟨i,fun x hx => by simp [cls,hx]⟩
  missing := by
    rintro x y hx hy (hb|hc)
    · exact separate h (support b hb).1 hx
    · exact hy (support c hc).2

theorem Step.join (b : Expr n 17) (i j) : Step b (.addEdges i j b) where
  moves t := ⟨t,fun _ hx => hx⟩
  missing := fun _ hy he => hy (support _ he).2

theorem Step.rename (b : Expr n 17) (i j) : Step b (.relabel i j b) where
  moves t := by
    refine ⟨if t = i then j else t,?_⟩
    intro x hx
    simp only [cls]
    split_ifs <;> (try simp only [Finset.mem_union]) <;> grind
  missing := fun _ hy he => hy (support _ he).2

theorem Step.mono (h : Step b c) : verts b ⊆ verts c := by
  intro x hx
  obtain ⟨i,hi⟩ := has_color b hx
  obtain ⟨j,hj⟩ := h.moves i
  exact class_mem c j (hj x hi)

/-- Time zero represents the initial subtree. Every later node contributes
one time, including unary operations, which have no arrivals. -/
structure Log (G : SimpleGraph (Fin n)) (a b : Expr n 17) where
  last : ℕ
  time : Fin n → ℕ
  col : ℕ → Fin n → Fin 17
  first : ∀ x, time x = 0 ↔ x ∈ verts a
  final : ∀ x, time x ≤ last ↔ x ∈ verts b
  top : ∀ x ∈ verts b, x ∈ cls b (col last x)
  keep : ∀ {x y t s}, time x ≤ t → time y ≤ t → t ≤ s → s ≤ last →
    col t x = col t y → col s x = col s y
  future : ∀ {x y z t}, time x ≤ t → time y ≤ t → t < time z → t ≤ last →
    col t x = col t y → G.Adj x z → G.Adj y z
  cross : ∀ {x y t}, time x < t → time y = t → t ≤ last → G.Adj x y →
    col t x ≠ col t y ∧
    ∀ {u v}, time u ≤ t → time v ≤ t → col t x = col t u → col t y = col t v → G.Adj u v

theorem paint (b : Expr n 17) : ∃ f : Fin n → Fin 17, ∀ x ∈ verts b, x ∈ cls b (f x) := by
  have aux (x) : ∃ i, x ∈ verts b → x ∈ cls b i := by
    by_cases h : x ∈ verts b
    · obtain ⟨i,hi⟩ := has_color b h
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  exact Classical.axiomOfChoice aux

theorem initial (h : Context G a) : Nonempty (Log G a a) := by
  obtain ⟨f,hf⟩ := paint a
  refine ⟨⟨0,fun x => if x ∈ verts a then 0 else 1, fun _ => f,
    by simp,by simp,hf,?_,?_,?_⟩⟩
  · intro _ _ _ _ _ _ _ _ eq; exact eq
  · intro x y z t hx hy hz ht eq he
    have h₀ : t = 0 := by omega
    subst t
    simp at hx hy hz
    exact h.persist (hf x hx) (by rw [eq]; exact hf y hy) (by intro h'; simp [h'] at hz) he
  · intro x y t hx _ ht; omega

theorem extend (p : Log G a b) (h : Step b c) (hc : Context G c) :
    Nonempty (Log G a c) := by
  obtain ⟨f,hf⟩ := paint c
  let T (x : Fin n) := if x ∈ verts b then p.time x else
    if x ∈ verts c then p.last+1 else p.last+2
  let F (t : ℕ) := if t ≤ p.last then p.col t else f
  have old {x t} (ht : t ≤ p.last) : T x ≤ t ↔ p.time x ≤ t := by
    have := p.final x
    unfold T
    split_ifs <;> grind
  have fin (x) : T x ≤ p.last+1 ↔ x ∈ verts c := by
    have := p.final x
    have hh : x ∈ verts b → x ∈ verts c := fun h' => h.mono h'
    unfold T
    split_ifs <;> grind
  have hc' {x} (hx : T x ≤ p.last+1) : x ∈ cls c (F (p.last+1) x) := by
    simpa [F, Nat.not_succ_le_self] using hf x ((fin x).mp hx)
  refine ⟨⟨p.last+1,T,F,?_,fin,fun x hx => hc' ((fin x).mpr hx),?_,?_,?_⟩⟩
  · intro x
    simpa [p.first] using old (x := x) (Nat.zero_le p.last)
  · intro x y t s hx hy ts sl eq
    by_cases hs : s ≤ p.last
    · have ht := ts.trans hs
      simp only [F,if_pos hs,if_pos ht] at eq ⊢
      exact p.keep ((old ht).mp hx) ((old ht).mp hy) ts hs eq
    have es : s = p.last+1 := by omega
    subst s
    by_cases ht : t ≤ p.last
    · simp only [F,if_pos ht] at eq
      have ex := (old ht).mp hx
      have ey := (old ht).mp hy
      have same := p.keep ex ey ht le_rfl eq
      obtain ⟨j,hj⟩ := h.moves (p.col p.last x)
      have bx := p.top x ((p.final x).mp (ex.trans ht))
      have by' := p.top y ((p.final y).mp (ey.trans ht))
      rw [← same] at by'
      exact (unique_color hc.valid (hc' (hx.trans ts)) (hj x bx)).trans
        (unique_color hc.valid (hj y by') (hc' (hy.trans ts)))
    · have : t = p.last+1 := by omega
      exact this ▸ eq
  · intro x y z t hx hy hz ht eq he
    by_cases ho : t ≤ p.last
    · simp only [F,if_pos ho] at eq
      exact p.future ((old ho).mp hx) ((old ho).mp hy)
        (lt_of_not_ge (fun h' => (not_le.mpr hz) ((old ho).mpr h'))) ho eq he
    have : t = p.last+1 := by omega
    subst t
    exact hc.persist (hc' hx) (by rw [eq]; exact hc' hy)
      (fun h' => (not_le.mpr hz) ((fin z).mpr h')) he
  · intro x y t hx hy ht he
    by_cases ho : t ≤ p.last
    · have bx := (p.final x).mp (((old ho).mp hx.le).trans ho)
      have by' := (p.final y).mp (((old ho).mp hy.le).trans ho)
      simp only [T,if_pos bx,if_pos by'] at hx hy
      obtain ⟨hne,hall⟩ := p.cross hx hy ho he
      simp only [F,if_pos ho]
      exact ⟨hne,fun hu hv => hall ((old ho).mp hu) ((old ho).mp hv)⟩
    have : t = p.last+1 := by omega
    rw [this] at hx hy ⊢
    have bx := (p.final x).mp ((old le_rfl).mp (Nat.le_of_lt_succ hx))
    have by' : y ∉ verts b := fun h' => (by
      have := (old le_rfl).mpr ((p.final y).mpr h')
      omega)
    obtain ⟨ne,all⟩ := hc.forced (hc' hx.le) (hc' hy.le) he (h.missing bx by')
    exact ⟨ne,fun hu hv ex ey => all (by rw [ex]; exact hc' hu) (by rw [ey]; exact hc' hv)⟩

theorem of_path (h : Below a b) (hb : Context G b) : Nonempty (Log G a b) := by
  induction h with
  | self => exact initial hb
  | left _ ih => exact extend (ih hb.left).some (.left hb.valid) hb
  | right _ ih => exact extend (ih hb.flip.left).some (.right hb.valid) hb
  | join _ ih => exact extend (ih hb.join).some (.join _ _ _) hb
  | rename _ ih => exact extend (ih hb.relabel).some (.rename _ _ _) hb

end Lax334601Proofs.History
