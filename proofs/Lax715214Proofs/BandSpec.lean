import Lax715214Proofs.BandPositions

namespace Lax715214Proofs.Band

open BandwidthBudget Finset
open scoped Classical

variable {N : ℕ}

abbrev Lit (N : ℕ) := Var N × Bool × Bool

/-- Physical positions of the two runs of a cell. The first and last
blank rows allow the tracks to start and end at common positions. -/
def trackA (lastGridCell cell : ℕ) : ℕ := cell + (cell - lastGridCell)
def trackB (columns cell : ℕ) : ℕ := cell + min columns (cell - 1)

def place (n : ℕ) (r : Rail N) : ℕ :=
  if r.2 then trackB n (r.1.val+1) else trackA (N-n) (r.1.val+1)

def location (i : Layer N) (b : Bool) : Rail N := (cell i,b)

def relevant (n : ℕ) (i : Layer N) (z : Var N) : Prop :=
  (cell i).val = z.1.1.val ∨ (cell i).val = z.1.1.val + 1 ∨ (cell i).val + n = z.1.1.val

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- Each layer carries at most three literals on distinct variables.
The side of a literal selects which signal of the pair sees it. -/
structure Spec (N : ℕ) where
  cols : ℕ
  positive : 0 < cols
  few : cols < N
  clause : Layer N → Finset (Lit N)
  small : ∀ i, (clause i).card ≤ 3
  blank : ∀ i, i.val = 0 → clause i = ∅
  distinct : ∀ i, ∀ u ∈ clause i, ∀ v ∈ clause i, u.1 = v.1 → u = v
  near : ∀ i, ∀ l ∈ clause i, relevant cols i l.1
  aligned : ∀ i, ∀ l ∈ clause i,
    Nat.dist (place cols (location i l.2.1)) (place cols l.1.1) ≤ 1

def Sat (D : Spec N) (ρ : Var N → Bool) : Prop :=
  ∀ i, (D.clause i).Nonempty → ∃ l ∈ D.clause i, ρ l.1 = l.2.2

def designates (l : Lit N) (t : Triple N) :=
  t.1 = l.1 ∧ (t.2 = none ∨ t.2 = some l.2.2)

def testEdge (D : Spec N) (s : Signal N) (t : Triple N) :=
  ∃ l ∈ D.clause s.1.1, s.2 = l.2.1 ∧ designates l t

def pads (D : Spec N) (i : Layer N) :=
  privatePads (before i) (after i) (D.clause i).card

def quota (D : Spec N) (s : Signal N) := (pads D s.1.1 + s.2.toNat) / 2

theorem quota_sum (D : Spec N) (x : Pos N) :
    quota D (x,false) + quota D (x,true) = pads D x.1 := by
  simp only [quota,Bool.toNat_false,Bool.toNat_true]
  omega

theorem quota_size (D : Spec N) (s : Signal N) :
    8169 ≤ quota D s ∧ quota D s ≤ 8192 := by
  have h := pad_bounds (before_le s.1.1) (after_le s.1.1) (D.small s.1.1)
  unfold quota pads
  cases s.2 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem quota_support (D : Spec N) (s : Signal N) :
    8195 ≤ quota D s + (if s.1.1.val = 0 then 26 else 0) + (nbr s.1).card := by
  have b : before s.1.1 = trackDegree ∨ (before s.1.1 = 0 ∧ (D.clause s.1.1).card = 0) := by
    unfold before
    split
    · exact .inr ⟨rfl,by rw [D.blank _ (by assumption),card_empty]⟩
    · exact .inl rfl
  have a : pads D s.1.1 / 2 ≤ quota D s := by unfold quota; omega
  have eq : before s.1.1 = 0 ↔ s.1.1.val = 0 := by simp [before,trackDegree]
  have h := signal_support (D.small _) b a
  simp only [eq] at h
  rw [nbr_size]
  omega

theorem pad_exact (D : Spec N) (i : Layer N) :
    pads D i + before i + 2 * after i + clauseCost (D.clause i).card = threshold := by
  have a := before_le i
  have b := after_le i
  have c := D.small i
  unfold pads privatePads threshold clauseCost trackDegree at *
  split <;> omega

theorem align_start (D : Spec N) (a b : Rail N) (ha : a.1.val = 0) (hb : b.1.val = 0) :
    place D.cols a = place D.cols b := by
  have := D.few
  unfold place trackA trackB
  split <;> split <;> omega

theorem align_end (D : Spec N) (a b : Rail N)
    (ha : a.1.val + 1 = N) (hb : b.1.val + 1 = N) :
    place D.cols a = place D.cols b := by
  have := D.few
  unfold place trackA trackB
  split <;> split <;> omega

theorem align_step (D : Spec N) (a b : Rail N)
    (side : a.2 = b.2) (close : Nat.dist a.1.val b.1.val ≤ 1) :
    Nat.dist (place D.cols a) (place D.cols b) ≤ 2 := by
  simp only [place,side,trackA,trackB,Nat.dist] at *
  split <;> omega

theorem link_near {x y : Pos N} (h : link x y) :
    Nat.dist (cell x.1).val (cell y.1).val ≤ 1 := by
  simp only [Nat.dist,cell]
  rcases h with ⟨a,_⟩ | ⟨a,_⟩ <;> omega

section Ends
variable [NeZero N]
def lastLayer (N : ℕ) [NeZero N] : Layer N := ⟨N*4-1,by have := NeZero.ne N; omega⟩
def terminal (N : ℕ) [NeZero N] : Pos N := (lastLayer N,0)

@[simp] theorem last_val : (lastLayer N).val + 1 = N*4 := by
  have := NeZero.ne N
  simp only [lastLayer]; omega
@[simp] theorem last_cell : (cell (lastLayer N)).val + 1 = N := by
  have := last_val (N := N)
  simp only [cell]; omega

end Ends

end Lax715214Proofs.Band
