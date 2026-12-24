import Lax334601Proofs.Member.Build
import Lax334601Proofs.Ram.Input
import Lax334601Proofs.Ram.Transfer
import Lax334601.Recognition

/-!
The verifier as a predicate on the bits of its input. It reads the instance from the odd
positions before the delimiter and the certificate after it, decodes both from unary, checks the
registered graph encoding and the certificate. Every step is a bounded sum, so the machine
calculus evaluates it.
-/

namespace Lax334601Proofs.Member

set_option autoImplicit false

open Machine

/-! ## Unary decoding of a sequence -/

def zerosS (s : ℕ → ℕ) (p : ℕ) : ℕ := total (fun i => 1 - s i) p
def decS (s : ℕ → ℕ) (L j : ℕ) : ℕ := total (fun i => if zerosS s i = j then s i else 0) L

theorem total_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) : total f n = total g n := by
  unfold total
  congr 1
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem zerosS_congr {s s' : ℕ → ℕ} {p : ℕ} (h : ∀ i < p, s i = s' i) :
    zerosS s p = zerosS s' p :=
  total_congr fun i hi => by rw [h i hi]

theorem decS_congr {s s' : ℕ → ℕ} {L : ℕ} (h : ∀ i < L, s i = s' i) (j : ℕ) :
    decS s L j = decS s' L j :=
  total_congr fun i hi => by
    rw [zerosS_congr fun i' hi' => h i' (by omega), h i hi]

theorem decS_word (l : List ℕ) (j : ℕ) : decS (word l) l.length j = decode l j := by
  unfold decS decode decodeFrom
  exact total_congr fun i _ => by rw [Nat.zero_add]; rfl

theorem zeros_rep (i p : ℕ) (c : List ℕ) :
    zeros (List.replicate i 1 ++ c) (i + p) = zeros c p := by
  induction i generalizing p with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, List.cons_append, show i + 1 + p = (i + p) + 1 by omega, zeros_cons,
      ih]
    simp

theorem zeros_encode (l : List ℕ) (c : List ℕ) (p : ℕ) :
    zeros (encode l ++ c) ((encode l).length + p) = l.length + zeros c p := by
  induction l with
  | nil => simp [encode]
  | cons i l ih =>
    rw [encode_cons, List.length_append, List.length_replicate, List.length_cons,
      List.append_assoc, show i + ((encode l).length + 1) + p = i + ((encode l).length + p + 1)
        by omega, zeros_rep, List.cons_append, zeros_cons, ih, List.length_cons]
    omega

theorem zeros_nil (p : ℕ) : zeros [] p = p := by
  induction p with
  | zero => rfl
  | succ p ih => unfold zeros at *; rw [total_succ, ih]; simp [word]

theorem count_encode (l : List ℕ) : zerosS (word (encode l)) (encode l).length = l.length := by
  have := zeros_encode l [] 0
  simp only [zeros_nil, Nat.add_zero, List.append_nil] at this
  exact this

/-! ## Bits of a pair -/

open Lax334601Proofs.Transfer.Bits Lax434930.Certificates Lax434930.PolynomialTime

theorem word_cons_succ (a : ℕ) (l : List ℕ) (i : ℕ) : word (a :: l) (i + 1) = word l i := by
  simp [word]

theorem natBits_cons (b : Bool) (x : Word) : natBits (b :: x) = (if b then 1 else 0) :: natBits x :=
  rfl

theorem natBits_length (x : Word) : (natBits x).length = x.length := by simp [natBits]

theorem pair_length (x y : Word) : (natBits (pair x y)).length = 2 * x.length + 1 + y.length := by
  rw [natBits_length]
  induction x with
  | nil => simp [pair]; omega
  | cons b x ih => simp [pair, ih]; omega

theorem pair_even (x y : Word) : ∀ j < x.length, word (natBits (pair x y)) (2 * j) = 0 := by
  induction x with
  | nil => intro j h; simp at h
  | cons b x ih =>
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      simp only [pair, natBits_cons]
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, word_cons_succ, word_cons_succ]
      exact ih j (by simp at hj; omega)

theorem pair_delim (x y : Word) : word (natBits (pair x y)) (2 * x.length) = 1 := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [pair, natBits_cons, List.length_cons]
    rw [show 2 * (x.length + 1) = 2 * x.length + 1 + 1 by omega, word_cons_succ, word_cons_succ, ih]

theorem pair_odd (x y : Word) :
    ∀ j < x.length, word (natBits (pair x y)) (2 * j + 1) = word (natBits x) j := by
  induction x with
  | nil => intro j h; simp at h
  | cons b x ih =>
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
      simp only [pair, natBits_cons]
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by omega, word_cons_succ, word_cons_succ,
        word_cons_succ]
      exact ih j (by simp at hj; omega)

theorem pair_tail (x y : Word) (i : ℕ) :
    word (natBits (pair x y)) (2 * x.length + 1 + i) = word (natBits y) i := by
  induction x with
  | nil => simp only [pair, natBits_cons, List.length_nil]; rw [show 2 * 0 + 1 + i = i + 1 by omega,
      word_cons_succ]
  | cons b x ih =>
    simp only [pair, natBits_cons, List.length_cons]
    rw [show 2 * (x.length + 1) + 1 + i = 2 * x.length + 1 + i + 1 + 1 by omega, word_cons_succ,
      word_cons_succ, ih]

theorem total_min (a L : ℕ) : total (fun i => flag (i < a)) L = min a L := by
  induction L with
  | zero => simp [total]
  | succ L ih =>
    rw [total_succ, ih]
    by_cases h : L < a
    · rw [flag_yes h]; omega
    · rw [flag_no h]; omega

theorem total_lt (a L : ℕ) (h : a ≤ L) : total (fun i => flag (i < a)) L = a := by
  rw [total_min]; omega

/-! ## The verifier -/

section
variable (w : List ℕ)

/-- The length of the first component of a pair. -/
noncomputable def lenX : ℕ := total (fun i => flag (∀ j < i + 1, word w (2 * j) = 0)) w.length
def bitX (i : ℕ) : ℕ := word w (2 * i + 1)
noncomputable def bitY (i : ℕ) : ℕ := word w (2 * lenX w + 1 + i)
noncomputable def lenY : ℕ := w.length - (2 * lenX w + 1)

noncomputable def entry (j : ℕ) : ℕ := decS (bitX w) (lenX w) j
noncomputable def entries : ℕ := zerosS (bitX w) (lenX w)
noncomputable def cert (j : ℕ) : ℕ := decS (bitY w) (lenY w) j

end

section
variable (e : ℕ → ℕ)

def vtx : ℕ := e 0
def edg : ℕ := e 1
def off (i : ℕ) : ℕ := e (2 + i)
def tgt (j : ℕ) : ℕ := e (3 + vtx e + j)

/-- The adjacency described by a word. -/
def Rel (u v : ℕ) : Prop :=
  ∃ j < 2 * edg e, off e u ≤ j ∧ j < off e (u + 1) ∧ tgt e j = v

/-- The registered graph encoding, with a symmetric irreflexive adjacency. -/
def GraphOk (N : ℕ) : Prop :=
  N = 3 + vtx e + 2 * edg e ∧ off e 0 = 0 ∧ off e (vtx e) = 2 * edg e ∧
  (∀ i < vtx e, off e i ≤ off e (i + 1)) ∧ (∀ j < 2 * edg e, tgt e j < vtx e) ∧
  (∀ u < vtx e, ∀ v < vtx e, Rel e u v → Rel e v u) ∧ (∀ u < vtx e, ¬ Rel e u u)

end

/-- The verifier for clique-width at most `k`. -/
def Accept (k : ℕ) (w : List ℕ) : Prop :=
  (lenX w = 0 ∨ bitX w (lenX w - 1) = 0) ∧ GraphOk (entry w) (entries w) ∧
  (vtx (entry w) = 0 ∨ CertOk (vtx (entry w)) (cert w) k (Rel (entry w)))

theorem lenX_pair (x y : Word) : lenX (natBits (pair x y)) = x.length := by
  unfold lenX
  rw [← total_lt x.length (natBits (pair x y)).length (by rw [pair_length]; omega)]
  refine total_congr fun i hi => ?_
  congr 1
  apply propext
  constructor
  · intro h
    by_contra hx
    have := h x.length (by omega)
    rw [pair_delim] at this
    exact absurd this one_ne_zero
  · intro h j hj
    exact pair_even x y j (by omega)

/-- On a pair, the verifier reads the two components. -/
theorem accept_pair (k : ℕ) (x y : Word) :
    Accept k (natBits (pair x y)) ↔
      (x.length = 0 ∨ word (natBits x) (x.length - 1) = 0) ∧
      GraphOk (decode (natBits x)) (zerosS (word (natBits x)) x.length) ∧
      (vtx (decode (natBits x)) = 0 ∨
        CertOk (vtx (decode (natBits x))) (decode (natBits y)) k (Rel (decode (natBits x)))) := by
  have lx := lenX_pair x y
  have bx : ∀ i < x.length, bitX (natBits (pair x y)) i = word (natBits x) i :=
    fun i hi => pair_odd x y i hi
  have ent : entry (natBits (pair x y)) = decode (natBits x) := by
    funext j
    unfold entry
    rw [lx, decS_congr bx, ← natBits_length x, decS_word]
  have num : entries (natBits (pair x y)) = zerosS (word (natBits x)) x.length := by
    unfold entries
    rw [lx, zerosS_congr bx]
  have ct : cert (natBits (pair x y)) = decode (natBits y) := by
    funext j
    unfold cert
    have ly : lenY (natBits (pair x y)) = (natBits y).length := by
      unfold lenY; rw [lx, pair_length, natBits_length]; omega
    rw [ly, decS_congr (s' := word (natBits y)) (fun i _ => by unfold bitY; rw [lx, pair_tail]),
      decS_word]
  unfold Accept
  rw [ent, num, ct, lx]
  by_cases h0 : x.length = 0
  · simp [h0]
  · rw [bx _ (by omega)]

end Lax334601Proofs.Member
