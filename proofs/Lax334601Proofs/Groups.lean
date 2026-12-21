import Lax334601Proofs.Body

/-! Names and membership tests used in both directions of the reduction. -/

namespace Lax334601Proofs.Scene
open Lax334601.ThreePartition Body Role Vertex
variable {A : Instance} {x : Vertex}

set_option genSizeOfSpec false
set_option genInjectivity false

def width (A : Instance) := 14 * A.b

theorem width_pos (A : Instance) : 0 < width A := by
  have := A.bounds 0 (by have := A.positive; omega)
  unfold width
  omega

theorem slots_width (A : Instance) : slots A = A.m * width A := by
  unfold slots width
  ac_rfl

theorem mem_clock {r : ℕ} {w' : Clock} :
    clock r w' ∈ vertices A ↔ r ≤ 2*slots A ∧ w' ∈ clockGroup A r := by
  simp [vertices, List.mem_flatMap, List.mem_map, Nat.lt_succ_iff]

theorem mem_item {j k : ℕ} {g : Role} :
    item j k g ∈ vertices A ↔ j < 3*A.m ∧ 0 < k ∧ k ≤ 14*A.a j ∧ g ∈ itemRoles := by
  simp only [vertices,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨_,_,_,_,eq⟩|⟨i,hi,l,hl,u,hu,eq⟩)
    · contradiction
    · obtain ⟨rfl,rfl,rfl⟩ := Vertex.item.inj eq
      exact ⟨hi,by omega,by omega,hu⟩
  · rintro ⟨hj,hk,hb,hg⟩
    exact .inr ⟨j,hj,k-1,by omega,g,hg,by rw [Nat.sub_add_cancel hk]⟩

def W (i : ℕ) (b : Bool) := clock (2*i) (.w b)
def X (i : ℕ) (b : Bool) := clock (2*(i+1)) (.x b)
def Y (i : ℕ) (b : Bool) := clock (2*(i+1)) (.y b)
def U (i : ℕ) := clock (2*i+1) .u
def E (i : ℕ) := clock (2*(i+1)) .e
def H (A : Instance) (b : Bool) := clock (2*slots A) (if b then .h2 else .h1)
def H₀ (A : Instance) := clock (2*slots A) (.guard .h)

variable {i r : ℕ}

theorem slots_pos (A : Instance) : 0 < slots A := by
  have hm := A.positive
  have hi := A.bounds 0 (by omega)
  exact Nat.mul_pos (by decide) (Nat.mul_pos hm (by omega))

theorem memW (hi : i < slots A) (b) : W i b ∈ vertices A := by
  cases b <;> simp [W,mem_clock,clockGroup,ne_of_lt hi] <;> omega

theorem memX (hi : i < slots A) (b) : X i b ∈ vertices A := by
  cases b <;> simp [X,mem_clock,clockGroup] <;> omega

theorem memY (hi : i < slots A) (b) : Y i b ∈ vertices A := by
  cases b <;> simp [Y,mem_clock,clockGroup] <;> omega

theorem memU (hi : i < slots A) : U i ∈ vertices A := by
  simp [U,mem_clock,clockGroup,show (2*i+1)%2 = 1 by omega]
  omega

theorem memE (hi : i < slots A) (hb : 14*A.b ∣ i+1) : E i ∈ vertices A := by
  simp [E,mem_clock,clockGroup,hb]
  split <;> simp <;> omega

theorem memH (A : Instance) (b) : H A b ∈ vertices A := by
  cases b <;> simp [H,mem_clock,clockGroup]

theorem memH₀ (A : Instance) : H₀ A ∈ vertices A := by
  simp [H₀,mem_clock,clockGroup]

theorem readW (i : ℕ) (b) :
    sig A (W i b) = (C b,[Role.h,if b then f3 else f2] ++ S (i+1)) := by
  simp [W,sig,clockSig]
theorem readX (i : ℕ) (b) :
    sig A (X i b) = (C b,if i+1 = slots A then [d] else [Role.h]) := by
  simp [X,sig,clockSig, show (2*(i+1) = 2*slots A) ↔ i+1 = slots A by omega]
theorem readE (i : ℕ) :
    sig A (E i) = if i+1 = slots A then (d,[f1]) else (c1,[d]) := by
  simp [E,sig,clockSig, show (2*(i+1) = 2*slots A) ↔ i+1 = slots A by omega]

theorem seesY (A : Instance) (i) (b) : edge A (U i) (Y i b) := by
  simp [U,Y,edge,earlier,show 2*i+1 ≠ 2*(i+1) by omega,show 2*i+1 < 2*(i+1) by omega]
  omega

theorem missesW (A : Instance) (i) (b) : ¬edge A (W i b) (U i) := by
  simp [U,W,edge,earlier]

/-- A single group on an item path. Its path position k starts at one. -/
structure Piece (A : Instance) where
  j : ℕ
  k : ℕ
  hj : j < 3*A.m
  hk : 0 < k
  bound : k ≤ 14*A.a j
  deriving DecidableEq

variable {a b : Piece A} {g : Role}

theorem Piece.ext (hj : a.j = b.j) (hk : a.k = b.k) : a = b := by
  cases a
  cases b
  simp_all

def Z (a : Piece A) (g : Role) := item a.j a.k g
def P (a : Piece A) := Z a b1
def L (a : Piece A) := Z a (if a.k % 2 = 1 then b2 else b3)
def D (a : Piece A) (b : Bool) := Z a (C b)
def group (a : Piece A) := itemRoles.map (Z a)

theorem zmem (a : Piece A) (hg : g ∈ itemRoles) : Z a g ∈ vertices A :=
  mem_item.mpr ⟨a.hj,a.hk,a.bound,hg⟩

theorem member (a : Piece A) (hg : g ∈ itemRoles) : Z a g ∈ group a :=
  List.mem_map.mpr ⟨_,hg,rfl⟩
theorem inP (a : Piece A) : P a ∈ group a := member a (by decide)
theorem inL (a : Piece A) : L a ∈ group a := member a (by split <;> decide)
theorem inD (a : Piece A) (d' : Bool) : D a d' ∈ group a := member a (by cases d' <;> decide)

theorem gmem (hx : x ∈ group a) : x ∈ vertices A := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
  exact zmem a hg

theorem readP (a : Piece A) : sig A (P a) = (b1,[d]) := rfl
theorem readL (a : Piece A) :
    sig A (L a) = (if a.k % 2 = 1 then b2 else b3,[d]) := by
  simp only [L,Z,sig,itemRead]
  split <;> simp
theorem readD (a : Piece A) (b : Bool) :
    sig A (D a b) = (C b,Role.h :: S a.k) := by
  cases b <;> rfl
theorem seesD (a : Piece A) (i : ℕ) (b : Bool) : edge A (D a b) (U i) := by
  cases b <;> simp [D,U,Z,edge,mixed,demand,C]

end Lax334601Proofs.Scene
