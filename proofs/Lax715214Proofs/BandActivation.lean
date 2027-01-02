import Lax715214Proofs.BandGuardCost

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {R : Rel (Vertex N)} {ρ : Var N → Bool} {x : Slot N}

noncomputable def activation (x : Slot N) : ℕ :=
  if Seed x then 0 else Nat.dist x.1.val (N*12000)+1

theorem activation_lt (x : Slot N) : activation x < 24000*N+1 := by
  have := x.1.val_lt
  have := NeZero.ne N
  simp only [activation,Nat.dist]
  split <;> omega

theorem one_step {g h : Group N} (e : g.val+1 = h.val) : successive g h := by
  left
  rw [← ZMod.natCast_zmod_val g,← ZMod.natCast_zmod_val h,← e]
  simp

theorem to_center {g : Group N} (ns : ¬SeedGroup g) :
    ∃ h, successive g h ∧ Nat.dist h.val (N*12000) < Nat.dist g.val (N*12000) := by
  have ne : g.val ≠ N*12000 := by
    intro e
    apply ns
    refine ⟨true,ZMod.val_injective _ ?_⟩
    rw [seed_val,Bool.toNat_true]
    have := NeZero.ne N
    omega
  have v := g.val_lt
  by_cases lt : g.val < N*12000
  · have e := ZMod.val_natCast_of_lt (by omega : g.val + 1 < 24000*N)
    refine ⟨↑(g.val+1),one_step e.symm,?_⟩
    rw [e]; unfold Nat.dist; omega
  · have e := ZMod.val_natCast_of_lt (by omega : g.val - 1 < 24000*N)
    refine ⟨↑(g.val-1),successive_symm (one_step ?_),?_⟩
    · rw [e]; omega
    · rw [e]; unfold Nat.dist; omega

theorem activation_paid (done : Aligned R)
    (earlier : ∀ x y, Joined R x → activation y < activation x → Joined R y) : Paid R := by
  intro x j
  by_cases hs : Seed x
  · exact .inl ⟨hs,done _⟩
  right
  by_cases sg : SeedGroup x.1
  · obtain ⟨b,e⟩ := sg
    have adj : successive x.1 (seed N (!b)).1 := by
      rw [e]
      cases b
      · exact seeds_adj
      · exact successive_symm seeds_adj
    refine .inl ⟨⟨b,e⟩,hs,{seed N (!b)},?_,by simp,?_⟩
    · exact singleton_subset_iff.mpr (mem_matched.mpr ⟨adj,fun a => hs a.1⟩)
    · intro y hy
      apply earlier _ _ j
      rw [mem_singleton.mp hy]
      simp [activation,hs]
  · obtain ⟨g,adj,lt⟩ := to_center sg
    refine .inr ⟨sg,({g} : Finset (Group N)) ×ˢ univ,?_,?_,?_⟩
    · intro y hy
      have e := mem_singleton.mp (mem_product.mp hy).1
      exact mem_matched.mpr ⟨by rw [e]; exact adj,fun a => hs a.1⟩
    · rw [card_product,card_univ,indices,card_singleton,one_mul]
    · intro y hy
      have e := mem_singleton.mp (mem_product.mp hy).1
      apply earlier _ _ j
      simp only [activation,if_neg hs,e]
      split <;> omega

def foldAt {X : Type} (time : X → ℕ) (k : ℕ) (a : X × Bool) :=
  (a.1,if time a.1 < k then false else a.2)

theorem fold_mono {X : Type} (time : X → ℕ) {i j : ℕ} (le : i ≤ j) (a b : X × Bool)
    (h : foldAt time i a = foldAt time i b) : foldAt time j a = foldAt time j b := by
  rcases a with ⟨x,a⟩
  rcases b with ⟨y,b⟩
  simp only [foldAt,Prod.mk.injEq] at h ⊢
  obtain ⟨rfl,e⟩ := h
  by_cases lt : time x < j
  · simp [lt]
  · simp [lt,show a = b by simpa [show ¬ time x < i by omega] using e]

@[simp] theorem fold_zero {X : Type} (time : X → ℕ) : foldAt time 0 = id := by
  funext a
  simp [foldAt]

theorem fold_end {X : Type} {time : X → ℕ} {k : ℕ} (all : ∀ x, time x < k)
    (a b : X × Bool) : foldAt time k a = foldAt time k b ↔ a.1 = b.1 := by
  simp [foldAt,all]

theorem foldPair {X : Type} (time : X → ℕ) (k : ℕ) (x : X) :
    foldAt time k (x,false) = foldAt time k (x,true) ↔ time x < k := by
  by_cases h : time x < k <;> simp [foldAt,h]

omit [NeZero N] in
theorem tag_signals {X Y : Type} {f : Triple N → X} {g : Guard N → Y}
    {time : Pos N → ℕ} {k : ℕ} (all : ∀ x, time x < k) :
    tags (foldAt time k) f g = tags Prod.fst f g := by
  apply rel_ext
  intro x y
  cases x <;> cases y <;> simp [tags,By,label,fold_end all]

omit [NeZero N] in
theorem tag_guards {X Y : Type} {f : Signal N → X} {g : Triple N → Y}
    {time : Slot N → ℕ} {k : ℕ} (all : ∀ x, time x < k) :
    tags f g (foldAt time k) = tags f g Prod.fst := by
  apply rel_ext
  intro x y
  cases x <;> cases y <;> simp [tags,By,label,fold_end all]

end Lax715214Proofs.Band
