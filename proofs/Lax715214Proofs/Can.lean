import Lax715214Proofs.Work

namespace Lax715214Proofs
open Machine
open Classical
noncomputable section

class Pack (α : Type) where
  enc : α → Tree

export Pack (enc)

def wt {α : Type} [Pack α] (a : α) := (enc a).weight

def bit (p : Prop) : ℕ := if p then 1 else 0

@[simp] theorem bit_one {p : Prop} : bit p = 1 ↔ p := by simp [bit]
@[simp] theorem bit_zero {p : Prop} : bit p = 0 ↔ ¬p := by simp [bit]
theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> decide

instance : Pack ℕ := ⟨.num⟩
instance : Pack Prop := ⟨fun p => .num (bit p)⟩
instance {α β : Type} [Pack α] [Pack β] : Pack (α × β) :=
  ⟨fun x => .pair (enc x.1) (enc x.2)⟩

variable {α β γ I J : Type} [Pack α] [Pack β] [Pack γ]

@[simp] theorem wt_nat (n : ℕ) : wt n = n+1 := rfl
@[simp] theorem wt_prop (p : Prop) : wt p = bit p+1 := rfl
@[simp] theorem wt_pair (x : α × β) : wt x = wt x.1 + wt x.2 + 1 := rfl

/-- The result has bounded representation size, and is uniformly computed
within a parameterized time bound. -/
structure Can (C : Context I) (f : I → α) : Prop where
  size : Bounded C (fun i => wt (f i))
  work : Work C (fun i => enc (f i))

variable {C : Context I} {D : Context J}
    {f g : I → α} {a b : I → ℕ} {u v : I → Prop}

theorem Can.congr (h : Can C f) (eq : ∀ i, f i = g i) : Can C g := funext eq ▸ h

theorem Can.iff (h : Can C u) (eq : ∀ i, u i ↔ v i) : Can C v :=
  h.congr (fun i => propext (eq i))

theorem Can.view {y : I → β} (h : Can C f) (eq : ∀ i, enc (f i) = enc (y i)) :
    Can C y := by
  refine ⟨?_,h.work.congr eq⟩
  apply h.size.of_le
  intro i
  simp only [wt,eq,Nat.le_refl]

theorem Can.pull (h : Can C f) (π : J → I) : Can (C.pull π) (fun j => f (π j)) :=
  ⟨h.size.pull π,h.work.pull π⟩

theorem Can.extend (h : Can C f) (π : J → I) (z : J → Tree) :
    Can (C.extend π z) (fun j => f (π j)) :=
  ⟨h.size.extend π z,h.work.extend π z⟩

theorem Can.arg (C : Context I) (π : J → I) (z : J → α)
    (bd : ∃ p : Budget, ∀ j, wt (z j) ≤ p.atInput C (π j)) :
    Can (C.extend π (fun j => enc (z j))) z := ⟨bd,Work.arg _ _ _⟩

theorem Can.pair {y : I → β} (h : Can C f) (k : Can C y) :
    Can C (fun i => (f i,y i)) :=
  ⟨(h.size.add k.size).add (.lit _ 1),h.work.pair k.work⟩

theorem Can.fst {y : I → α × β} (h : Can C y) : Can C (fun i => (y i).1) :=
  ⟨h.size.of_le (by intro i; rw [wt_pair]; omega),
   Work.projLeft (g := fun i => enc (y i).2) h.work⟩

theorem Can.snd {y : I → α × β} (h : Can C y) : Can C (fun i => (y i).2) :=
  ⟨h.size.of_le (by intro i; rw [wt_pair]; omega),
   Work.projRight (f := fun i => enc (y i).1) h.work⟩

theorem Can.lit (C : Context I) (n : ℕ) : Can C (fun _ => n) :=
  ⟨.lit C (n+1),.lit C n⟩

theorem Can.prop (C : Context I) (p : Prop) : Can C (fun _ => p) :=
  ⟨.lit C (wt p),.lit C (bit p)⟩

theorem Can.bound (h : Can C a) : Bounded C a :=
  h.size.of_le (fun i => Nat.le_succ (a i))

theorem Can.read (h : Can C a) (eq : ∀ i, (C.tape i)[a i]?.getD 0 = b i) (bd : Bounded C b) :
    Can C b :=
  ⟨bd.add (.lit C 1),Work.read (a := a) h.work eq bd⟩

theorem Can.add (h : Can C a) (k : Can C b) : Can C (fun i => a i + b i) :=
  ⟨(h.bound.add k.bound).add (.lit C 1),
    Work.op (a := a) (b := b) .add h.work k.work (h.bound.add k.bound)⟩

theorem Can.sub (h : Can C a) (k : Can C b) : Can C (fun i => a i - b i) :=
  have z : Bounded C (fun i => a i - b i) := h.bound.of_le (fun _ => Nat.sub_le _ _)
  ⟨z.add (.lit C 1),Work.op (a := a) (b := b) .sub h.work k.work z⟩

theorem Can.mul (h : Can C a) (k : Can C b) : Can C (fun i => a i * b i) :=
  ⟨(h.bound.mul k.bound).add (.lit C 1),
    Work.op (a := a) (b := b) .mul h.work k.work (h.bound.mul k.bound)⟩

theorem Can.test {t : I → Tree} (h : Work C t) (eq : ∀ i, t i ≠ .num 0 ↔ u i) :
    Can C u := by
  refine ⟨(Bounded.lit C 2).of_le (by intro i; rw [wt_prop]; have := bit_le (u i);omega),
    h.branch eq ?_ ?_⟩
  · apply (Work.lit _ 1).congr
    intro i
    change Tree.num 1 = .num (bit (u i.val))
    rw [bit_one.mpr i.property]
  · apply (Work.lit _ 0).congr
    intro i
    change Tree.num 0 = .num (bit (u i.val))
    rw [bit_zero.mpr i.property]

theorem Can.byCases (h : Can C u)
    (yes : Can (C.pull (Subtype.val : Subtype u → I)) (fun j => f j.val))
    (no : Can (C.pull (Subtype.val : {i // ¬ u i} → I)) (fun j => f j.val)) :
    Can C f := by
  refine ⟨?_,h.work.branch (u := u) ?_ yes.work no.work⟩
  · obtain ⟨p,hp⟩ := yes.size
    obtain ⟨q,hq⟩ := no.size
    refine ⟨p+q,fun i => ?_⟩
    by_cases k : u i
    · exact (hp ⟨i,k⟩).trans (Nat.le_add_right _ _)
    · exact (hq ⟨i,k⟩).trans (Nat.le_add_left _ _)
  · intro i
    change Tree.num (bit (u i)) ≠ .num 0 ↔ _
    simp

theorem Can.ite [∀ i, Decidable (u i)] (h : Can C u) (hf : Can C f) (hg : Can C g) :
    Can C (fun i => if u i then f i else g i) := by
  apply h.byCases
  · exact (hf.pull _).congr (fun i => (if_pos i.property).symm)
  · exact (hg.pull _).congr (fun i => (if_neg i.property).symm)

theorem Can.lt (ha : Can C a) (hb : Can C b) : Can C (fun i => a i < b i) := by
  apply Can.test (hb.sub ha).work
  intro i
  change Tree.num (b i - a i) ≠ .num 0 ↔ _
  simp; omega

theorem Can.not (h : Can C u) : Can C (fun i => ¬ u i) :=
  (h.ite (.prop _ False) (.prop _ True)).iff (by intro i; simp)

theorem Can.le (ha : Can C a) (hb : Can C b) : Can C (fun i => a i ≤ b i) :=
  (hb.lt ha).not.iff (fun _ => Nat.not_lt)

theorem Can.and (h : Can C u) (k : Can C v) : Can C (fun i => u i ∧ v i) :=
  (h.ite k (.prop _ False)).iff (by intro i; simp)

theorem Can.or (h : Can C u) (k : Can C v) : Can C (fun i => u i ∨ v i) :=
  (h.ite (.prop _ True) k).iff (by intro i; simp; tauto)

theorem Can.imp (h : Can C u) (k : Can C v) : Can C (fun i => u i → v i) :=
  (h.not.or k).iff (by intro i; tauto)

theorem Can.iffTest (h : Can C u) (k : Can C v) : Can C (fun i => u i ↔ v i) :=
  ((h.imp k).and (k.imp h)).iff (by intro i; tauto)

theorem Can.toBit (h : Can C u) : Can C (fun i => bit (u i)) :=
  h.view (fun _ => rfl)

theorem Can.eqNat (h : Can C a) (k : Can C b) : Can C (fun i => a i = b i) :=
  ((h.le k).and (k.le h)).iff (fun _ => le_antisymm_iff.symm)

end
end Lax715214Proofs
