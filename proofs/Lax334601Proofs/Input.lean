import Lax334601Proofs.Bounded
import Lax334601.CliqueWidth17Hard

namespace Lax334601Proofs.Machine
open Lax334601.ThreePartition Lax334601.CliqueWidth17Hard
variable {α β γ : Type} {X : Context α} {Y : Context β} {Z : Context γ}
  {a : α → Instance} {f g : α → ℕ} {π : β → α}

theorem total_head (f : ℕ → ℕ) (n) :
    total f (n+1) = f 0 + total (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total_succ,ih,total_succ (fun i => f (i+1)),Nat.add_assoc]

/-- Count the zero delimiters preceding a position. -/
def zeros (x : List ℕ) (p : ℕ) := total (fun i => 1 - word x i) p

def decodeFrom (x : List ℕ) (j d : ℕ) :=
  total (fun i => if d + zeros x i = j then word x i else 0) x.length

def decode (x : List ℕ) (j : ℕ) := decodeFrom x j 0

def encode (l : List ℕ) := l.flatMap fun i => List.replicate i 1 ++ [0]

theorem zeros_cons (x : List ℕ) (i p : ℕ) :
    zeros (i::x) (p+1) = 1-i + zeros x p := by
  unfold zeros
  rw [total_head]
  simp [word]

theorem decode_cons (x : List ℕ) (i j d : ℕ) :
    decodeFrom (i::x) j d = (if d = j then i else 0) + decodeFrom x j (d+(1-i)) := by
  unfold decodeFrom
  rw [List.length_cons,total_head]
  simp only [zeros_cons,← Nat.add_assoc,word,List.getElem?_cons_succ,List.getElem?_cons_zero,
    Option.getD_some]
  rfl

theorem decode_digit (x : List ℕ) (i j d : ℕ) :
    decodeFrom (List.replicate i 1 ++ 0::x) j d =
    (if d = j then i else 0) + decodeFrom x j (d+1) := by
  induction i with
  | zero => simp [decode_cons]
  | succ i ih =>
    rw [List.replicate_succ,List.cons_append,decode_cons]
    simp only [Nat.sub_self,Nat.add_zero,ih]
    split <;> omega

theorem encode_cons (i : ℕ) (l : List ℕ) :
    encode (i::l) = List.replicate i 1 ++ 0::encode l := by
  simp [encode]

theorem decode_past (l : List ℕ) (j d : ℕ) (h : j < d) :
    decodeFrom (encode l) j d = 0 := by
  induction l generalizing d with
  | nil => rfl
  | cons i l ih =>
    rw [encode_cons,decode_digit,if_neg (ne_of_gt h),ih _ (by omega)]

theorem decode_index (l : List ℕ) (j d : ℕ) :
    decodeFrom (encode l) (d+j) d = word l j := by
  induction l generalizing j d with
  | nil => simp [encode,decodeFrom,word,total]
  | cons i l ih =>
    rw [encode_cons,decode_digit]
    cases j with
    | zero => simp [decode_past l d (d+1) (by omega),word]
    | succ j =>
      rw [if_neg (by omega),Nat.zero_add,show d + j.succ = d+1+j by omega,ih]
      simp [word]

theorem decode_encode (l : List ℕ) (j : ℕ) : decode (encode l) j = word l j := by
  simpa [decode] using decode_index l j 0

theorem input_bits (A : Instance) (i : ℕ) : word (unary A) i ≤ 1 := by
  unfold word
  cases h : (unary A)[i]? with
  | none => decide
  | some v =>
    have hv := List.mem_of_getElem? h
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hv
    rcases List.mem_append.mp hj with hm|hm
    · obtain rfl := (List.mem_replicate.mp hm).2
      decide
    · obtain rfl := List.mem_singleton.mp hm
      decide

def Input (X : Context α) (a : α → Instance) := ∀ b, X.input b = unary (a b)

theorem Input.lift (ha : Input X a) (e : Extends Y X π) : Input Y (fun b => a (π b)) :=
  fun b => (e.input b).trans (ha _)

theorem Calc.zeros (hp : Calc X f) :
    Calc X (fun b => Machine.zeros (X.input b) (f b)) := by
  apply hp.sum (fun b i => 1 - word (X.input b) i)
  intro β Y π e i hi _
  exact ((Calc.const Y 1).sub hi.input).congr (by intro b; rw [e.input])

theorem Calc.decode (hj : Calc X f) : Calc X (fun b => Machine.decode (X.input b) (f b)) := by
  apply (Calc.length X).sum (fun b i =>
    if 0 + Machine.zeros (X.input b) i = f b then word (X.input b) i else 0)
  intro β Y π e i hi _
  have cond := ((Calc.const Y 0).add hi.zeros).eq (hj.lift e)
  exact (cond.ite hi.input (Calc.const Y 0)).congr (by intro b; rw [e.input])

def fields (A : Instance) := A.m :: A.b :: (List.range (3*A.m)).map A.a

theorem Input.field (h : Input X a) (hj : Calc X f) :
    Calc X (fun b => word (fields (a b)) (f b)) := by
  apply hj.decode.congr
  intro b
  rw [h]
  exact decode_encode (fields (a b)) (f b)

theorem Input.m (h : Input X a) : Calc X (fun b => (a b).m) :=
  h.field (Calc.const X 0)
theorem Input.b (h : Input X a) : Calc X (fun b => (a b).b) :=
  h.field (Calc.const X 1)

theorem Input.weight (h : Input X a) (hj : Calc X f) (lt : ∀ b, f b < 3*(a b).m) :
    Calc X (fun b => (a b).a (f b)) := by
  refine (h.field (hj.add (Calc.const X 2))).congr ?_
  intro b
  have up : f b < (List.range (3*(a b).m)).length := by simpa using lt b
  simp [fields,word,List.getElem?_eq_getElem up]

end Lax334601Proofs.Machine
