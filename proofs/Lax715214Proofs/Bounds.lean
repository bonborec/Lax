import Lax715214Proofs.Terms
import Mathlib.Computability.Partrec

namespace Lax715214Proofs
open Machine

/-- A parameter and a size measure for each member of a family of inputs.
The environment holds the variables bound by enclosing computations. -/
structure Context (I : Type) where
  par : I → ℕ
  size : I → ℕ
  tape : I → List ℕ
  env : I → Tree

variable {I J : Type}
def Context.pull (C : Context I) (f : J → I) : Context J :=
  ⟨C.par ∘ f,C.size ∘ f,C.tape ∘ f,C.env ∘ f⟩

def Context.extend (C : Context I) (f : J → I) (v : J → Tree) : Context J :=
  { C.pull f with env := fun j => .pair (C.env (f j)) (v j) }

/-- A common asymptotic bound, evaluated at the outer parameter and size
even in inner loops. -/
structure Budget where
  val : ℕ → ℕ → ℕ
  bound : ∃ f : ℕ → ℕ, Primrec f ∧ ∃ c : ℕ, ∀ k n, val k n ≤ f k * (n+1)^c

namespace Budget

def lit (a : ℕ) : Budget :=
  ⟨fun _ _ => a,fun _ => a,Primrec.const a,0,by simp⟩

def size : Budget :=
  ⟨fun _ n => n,fun _ => 1,Primrec.const _,1,by simp⟩

instance : Add Budget := ⟨fun p q => {
  val := fun k n => p.val k n + q.val k n
  bound := by
    obtain ⟨f,hf,c,hc⟩ := p.bound
    obtain ⟨g,hg,d,hd⟩ := q.bound
    refine ⟨_,Primrec.nat_add.comp hf hg,c+d,fun k n => ?_⟩
    rw [Nat.add_mul]
    exact Nat.add_le_add
      ((hc k n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
      ((hd k n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))) }⟩

instance : Mul Budget := ⟨fun p q => {
  val := fun k n => p.val k n * q.val k n
  bound := by
    obtain ⟨f,hf,c,hc⟩ := p.bound
    obtain ⟨g,hg,d,hd⟩ := q.bound
    refine ⟨_,Primrec.nat_mul.comp hf hg,c+d,fun k n => ?_⟩
    rw [Nat.pow_add]
    apply (Nat.mul_le_mul (hc k n) (hd k n)).trans
    exact le_of_eq (by ac_rfl) }⟩

def atInput (p : Budget) (C : Context I) (i : I) := p.val (C.par i) (C.size i)

@[simp] theorem lit_apply (a : ℕ) (C : Context I) (i : I) :
    (lit a).atInput C i = a := rfl
end Budget

/-- Polynomial in input size with a primitive recursive parameter factor. -/
def Bounded (C : Context I) (v : I → ℕ) : Prop :=
  ∃ p : Budget, ∀ i, v i ≤ p.atInput C i

/-- Bounded independently of the size of the graph. -/
def Small (C : Context I) (v : I → ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Primrec f ∧ ∀ i, v i ≤ f (C.par i)

variable {C : Context I} {f g : I → ℕ}

theorem Bounded.lit (C : Context I) (a : ℕ) : Bounded C (fun _ => a) :=
  ⟨.lit a,fun _ => le_rfl⟩
theorem Bounded.size (C : Context I) : Bounded C C.size := ⟨.size,fun _ => le_rfl⟩
theorem Bounded.of_le (h : Bounded C f) (le : ∀ i, g i ≤ f i) : Bounded C g := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun i => (le i).trans (hp i)⟩
theorem Bounded.add (h : Bounded C f) (k : Bounded C g) : Bounded C (fun i => f i + g i) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p+q,fun i => Nat.add_le_add (hp i) (hq i)⟩
theorem Bounded.mul (h : Bounded C f) (k : Bounded C g) : Bounded C (fun i => f i * g i) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q,fun i => Nat.mul_le_mul (hp i) (hq i)⟩
theorem Bounded.pull (h : Bounded C f) (a : J → I) : Bounded (C.pull a) (fun j => f (a j)) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun j => hp (a j)⟩
theorem Bounded.extend (h : Bounded C f) (a : J → I) (v : J → Tree) :
    Bounded (C.extend a v) (fun j => f (a j)) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun j => hp (a j)⟩

theorem Small.lit (C : Context I) (a : ℕ) : Small C (fun _ => a) :=
  ⟨_,Primrec.const a,fun _ => le_rfl⟩
theorem Small.par (C : Context I) : Small C C.par :=
  ⟨_,Primrec.id,fun _ => le_rfl⟩
theorem Small.bounded (h : Small C f) : Bounded C f := by
  obtain ⟨p,hp,le⟩ := h
  exact ⟨⟨fun k _ => p k,p,hp,0,by simp⟩,le⟩
theorem Small.of_le (h : Small C f) (le : ∀ i, g i ≤ f i) : Small C g := by
  obtain ⟨p,hp,h'⟩ := h
  exact ⟨p,hp,fun i => (le i).trans (h' i)⟩
theorem Small.add (h : Small C f) (k : Small C g) : Small C (fun i => f i + g i) := by
  obtain ⟨p,hp,h'⟩ := h
  obtain ⟨q,hq,k'⟩ := k
  exact ⟨_,Primrec.nat_add.comp hp hq,fun i => Nat.add_le_add (h' i) (k' i)⟩
theorem Small.mul (h : Small C f) (k : Small C g) : Small C (fun i => f i * g i) := by
  obtain ⟨p,hp,h'⟩ := h
  obtain ⟨q,hq,k'⟩ := k
  exact ⟨_,Primrec.nat_mul.comp hp hq,fun i => Nat.mul_le_mul (h' i) (k' i)⟩
theorem Small.pow (h : Small C f) (k : Small C g) : Small C (fun i => f i ^ g i) := by
  obtain ⟨p,hp,h'⟩ := h
  obtain ⟨q,hq,k'⟩ := k
  have pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  refine ⟨_,pow.comp (Primrec.nat_add.comp hp (Primrec.const 1)) hq,fun i => ?_⟩
  exact (Nat.pow_le_pow_left (show f i ≤ p (C.par i)+1 from Nat.le_succ_of_le (h' i)) _).trans
    (Nat.pow_le_pow_right (by omega) (k' i))
theorem Small.extend (h : Small C f) (a : J → I) (v : J → Tree) :
    Small (C.extend a v) (fun j => f (a j)) := by
  obtain ⟨p,hp,h'⟩ := h
  exact ⟨p,hp,fun j => h' (a j)⟩

end Lax715214Proofs
