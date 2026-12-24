import Lax334601.Recognition
import Lax334601Proofs.Member.Spec

/-!
Correctness of the verifier: a word encodes a graph of clique-width at most `k` exactly when
some certificate of polynomial length makes the verifier accept.
-/

namespace Lax334601Proofs.Member

set_option autoImplicit false

open Machine Lax271696.GraphEncoding Lax271696.CliqueExpr Lax334601.Recognition
open Lax334601Proofs.Transfer.Bits Lax434930.Certificates Lax434930.PolynomialTime

theorem natBits_flatMap (l : List ℕ) :
    natBits (l.flatMap Lax429075.Encoding.encodeNat) = encode l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, encode_cons, ← ih]
    simp [natBits, Lax429075.Encoding.encodeNat]

/-- Words ending in a zero bit are encodings of lists. -/
theorem flatMap_of_last : ∀ x : Word, (x.length = 0 ∨ word (natBits x) (x.length - 1) = 0) →
    ∃ l : List ℕ, x = l.flatMap Lax429075.Encoding.encodeNat
  | [], _ => ⟨[], rfl⟩
  | b :: x, h => by
    have last : x.length = 0 ∨ word (natBits x) (x.length - 1) = 0 := by
      rcases Nat.eq_zero_or_pos x.length with h0 | h0
      · exact Or.inl h0
      · right
        rcases h with h | h
        · simp at h
        · simp only [List.length_cons, Nat.add_sub_cancel, natBits_cons] at h
          rwa [show x.length = x.length - 1 + 1 by omega, word_cons_succ] at h
    obtain ⟨l, rfl⟩ := flatMap_of_last x last
    cases b with
    | false => exact ⟨0 :: l, rfl⟩
    | true =>
      cases l with
      | nil =>
        simp only [List.flatMap_nil, List.length_cons, List.length_nil, Nat.zero_add,
          Nat.sub_self, natBits_cons, if_true] at h
        simp [word] at h
      | cons a l => exact ⟨(a + 1) :: l, by simp [Lax429075.Encoding.encodeNat,
          List.replicate_succ]⟩

theorem last_of_flatMap (l : List ℕ) :
    let x := l.flatMap Lax429075.Encoding.encodeNat
    x.length = 0 ∨ word (natBits x) (x.length - 1) = 0 := by
  intro x
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · exact Or.inl rfl
  · right
    have : x = (l'.flatMap Lax429075.Encoding.encodeNat ++ List.replicate a true) ++ [false] := by
      simp [x, Lax429075.Encoding.encodeNat]
    rw [this]
    simp [natBits, word]

theorem encode_length (l : List ℕ) : (encode l).length = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [encode_cons]; simp [ih]; omega

theorem sum_le_of_le {l : List ℕ} {B : ℕ} (h : ∀ e ∈ l, e ≤ B) : l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have := ih fun e he => h e (by simp [he])
    have := h i (by simp)
    omega

theorem head_le_sum {l : List ℕ} (h : l ≠ []) : word l 0 ≤ l.sum := by
  cases l with
  | nil => exact absurd rfl h
  | cons i l => simp [word]

/-! ## Graph words -/

section Graph
variable {l : List ℕ} {n : ℕ} {G : SimpleGraph (Fin n)}

theorem off_le (e : ℕ → ℕ) (mono : ∀ i < vtx e, off e i ≤ off e (i + 1)) :
    ∀ i j, i ≤ j → j ≤ vtx e → off e i ≤ off e j := by
  intro i j hij hj
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | lt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (mono j (by omega))

theorem rel_iff (h : EncodesGraph l n G) (u v : Fin n) :
    G.Adj u v ↔ Rel (word l) u v := by
  have vn : vtx (word l) = n := by rw [← h.vertexCount_eq]; simp [vtx, vertexCount, word]
  rw [h.adj_iff]
  unfold Rel
  have offs (i : ℕ) : off (word l) i = offset l i := by simp [off, offset, word]
  have tg (j : ℕ) : tgt (word l) j = target l j := by
    simp [tgt, target, word, vn, ← h.vertexCount_eq]
  have ed : edg (word l) = edgeCount l := by simp [edg, edgeCount, word]
  simp only [offs, tg, ed]
  have := off_le (word l) (fun i hi => by rw [offs, offs]; exact h.offset_mono i (by omega))
    (u + 1) (vtx (word l)) (by omega) le_rfl
  rw [offs, vn, offs, h.offset_last] at this
  constructor
  · rintro ⟨j, a, b, c⟩
    exact ⟨j, by omega, a, b, c⟩
  · rintro ⟨j, -, a, b, c⟩
    exact ⟨j, a, b, c⟩

theorem word_fields (l : List ℕ) :
    vtx (word l) = vertexCount l ∧ edg (word l) = edgeCount l ∧
    (∀ i, off (word l) i = offset l i) ∧ ∀ j, tgt (word l) j = target l j := by
  refine ⟨?_, ?_, fun i => ?_, fun j => ?_⟩ <;>
    simp [vtx, vertexCount, edg, edgeCount, off, offset, tgt, target, word]

theorem graphOk_of (h : EncodesGraph l n G) : GraphOk (word l) l.length := by
  obtain ⟨vc, ec, of, tg⟩ := word_fields l
  have vn : vtx (word l) = n := vc.trans h.vertexCount_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.length_eq, vn, ec]
  · rw [of, h.offset_zero]
  · rw [of, vn, h.offset_last, ec]
  · intro i hi; rw [of, of]; exact h.offset_mono i (by omega)
  · intro j hj; rw [tg, vn]; exact h.target_lt j (by rw [← ec]; exact hj)
  · intro u hu v hv r
    rw [vn] at hu hv
    exact (rel_iff h ⟨v, hv⟩ ⟨u, hu⟩).mp (G.adj_symm ((rel_iff h ⟨u, hu⟩ ⟨v, hv⟩).mpr r))
  · intro u hu r
    rw [vn] at hu
    exact G.irrefl ((rel_iff h ⟨u, hu⟩ ⟨u, hu⟩).mpr r)

/-- The graph described by a checked word. -/
def graphOf (e : ℕ → ℕ) (N : ℕ) (h : GraphOk e N) : SimpleGraph (Fin (vtx e)) where
  Adj u v := Rel e u v
  symm := ⟨fun u v r => h.2.2.2.2.2.1 u u.isLt v v.isLt r⟩
  loopless := ⟨fun u r => h.2.2.2.2.2.2 u u.isLt r⟩

theorem encodes_of (h : GraphOk (word l) l.length) :
    EncodesGraph l (vtx (word l)) (graphOf _ _ h) := by
  obtain ⟨vc, ec, of, tg⟩ := word_fields l
  obtain ⟨len, o0, on, mono, tl, -, -⟩ := h
  refine ⟨vc.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [len, ec]
  · rw [← of, o0]
  · rw [← of, on, ec]
  · intro i hi; rw [← of, ← of]; exact mono i (by omega)
  · intro j hj; rw [← tg]; exact tl j (by rw [ec]; exact hj)
  · intro u v
    show Rel (word l) u v ↔ _
    have := off_le (word l) mono (u + 1) (vtx (word l)) (by omega) le_rfl
    rw [on] at this
    unfold Rel
    simp only [of, tg]
    rw [of, ec] at this
    constructor
    · rintro ⟨j, -, a, b, c⟩
      exact ⟨j, a, b, c⟩
    · rintro ⟨j, a, b, c⟩
      exact ⟨j, by omega, a, b, c⟩

end Graph

end Lax334601Proofs.Member

namespace Lax334601Proofs.Member

set_option autoImplicit false

open Machine Lax271696.GraphEncoding Lax271696.CliqueExpr Lax334601.Recognition
open Lax334601Proofs.Transfer.Bits Lax434930.Certificates Lax434930.PolynomialTime
open Lax334601Proofs.CW7

theorem entries_le {n k : ℕ} {G : SimpleGraph (Fin n)} {N : ℕ → Node n k} {s : ℕ}
    (h : Good G N s) : ∀ e ∈ certList N s, e ≤ s + k := by
  intro e he
  simp only [certList, List.mem_cons, List.mem_flatMap, List.mem_range] at he
  rcases he with rfl | ⟨t, ht, he⟩
  · omega
  obtain ⟨⟨ha, hb⟩, -⟩ := h t ht
  simp only [Node.code, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
    List.mem_map, List.mem_finRange, true_and] at he
  rcases he with rfl | rfl | rfl | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases (N t).fork <;> simp; omega
  · omega
  · omega
  · cases (N t).mem v <;> simp; omega
  · have := ((N t).lab v).isLt; omega
  · have := ((N t).out v).isLt; omega

theorem card_le {n : ℕ} (P : Fin n → Prop) : card P ≤ n := by
  classical
  unfold card
  exact (Finset.card_le_univ _).trans (by simp)

/-- The certificate length allowed for an instance of length `L`. -/
def bound (k L : ℕ) : ℕ := (1 + 2 * L * (3 + 3 * L)) * (2 * L + k + 1)

/-- The verifier accepts some short certificate exactly for the members of the language. -/
theorem correct (k : ℕ) (x : Word) : x ∈ CliqueWidthAtMost k ↔
    ∃ y : Word, y.length ≤ bound k x.length ∧ Accept k (natBits (pair x y)) := by
  constructor
  · rintro ⟨l, n, G, rfl, hE, hc⟩
    have dx : decode (natBits (l.flatMap Lax429075.Encoding.encodeNat)) = word l := by
      funext j; rw [natBits_flatMap, decode_encode]
    have zx : zerosS (word (natBits (l.flatMap Lax429075.Encoding.encodeNat)))
        (l.flatMap Lax429075.Encoding.encodeNat).length = l.length := by
      rw [← natBits_length, natBits_flatMap, count_encode]
    have vn : vtx (word l) = n := (word_fields l).1.trans hE.vertexCount_eq
    have gok := graphOk_of hE
    have base (y : Word) (h : n = 0 ∨ CertOk n (decode (natBits y)) k (Rel (word l))) :
        Accept k (natBits (pair (l.flatMap Lax429075.Encoding.encodeNat) y)) := by
      rw [accept_pair, dx, zx, vn]
      exact ⟨last_of_flatMap l, gok, h⟩
    by_cases hn : n = 0
    · exact ⟨[], Nat.zero_le _, base [] (Or.inl hn)⟩
    obtain ⟨e, hv⟩ := hc.resolve_left hn
    have t : Tree G.Adj (fun _ => True) (Model.label e) :=
      (Model.tree_of_below hv .self).congr (fun v => by simp [hv.verts_eq]) fun _ _ => rfl
    obtain ⟨N, s, good, pos, mem0, -, size⟩ := build t ⟨⟨0, by omega⟩, trivial⟩
    have cok := certOk_of_good good pos (fun v => (mem0 v).mpr trivial) (rel_iff hE)
    refine ⟨(certList N s).flatMap Lax429075.Encoding.encodeNat, ?_, base _ (Or.inr ?_)⟩
    · rw [← natBits_length, natBits_flatMap, encode_length]
      have sum := sum_le_of_le (entries_le good)
      have cn := card_le (n := n) (fun _ => True)
      have len : (certList N s).length = 1 + s * (3 + 3 * n) := by
        simp [certList, List.length_flatMap, Node.code_length]; omega
      have nx : n ≤ (l.flatMap Lax429075.Encoding.encodeNat).length := by
        rw [← natBits_length, natBits_flatMap, encode_length]
        have : n ≤ l.sum := by
          rw [← vn]
          exact head_le_sum (List.ne_nil_of_length_pos (by rw [hE.length_eq]; omega))
        omega
      set L := (l.flatMap Lax429075.Encoding.encodeNat).length
      have s2 : s ≤ 2 * L := by omega
      have h1 : 1 + s * (3 + 3 * n) ≤ 1 + 2 * L * (3 + 3 * L) :=
        Nat.add_le_add_left (Nat.mul_le_mul s2 (by omega)) 1
      have h2 : (1 + s * (3 + 3 * n)) * (s + k + 1) ≤ bound k L :=
        Nat.mul_le_mul h1 (by omega)
      have : (certList N s).sum + (certList N s).length ≤
          (1 + s * (3 + 3 * n)) * (s + k + 1) := by
        rw [len] at sum ⊢; rw [Nat.mul_succ]; omega
      omega
    · rw [natBits_flatMap, show decode (encode (certList N s)) = word (certList N s) from
        funext fun j => decode_encode _ j]
      exact cok
  · rintro ⟨y, -, acc⟩
    rw [accept_pair] at acc
    obtain ⟨wf, gok, cond⟩ := acc
    obtain ⟨l, rfl⟩ := flatMap_of_last x wf
    have dx : decode (natBits (l.flatMap Lax429075.Encoding.encodeNat)) = word l := by
      funext j; rw [natBits_flatMap, decode_encode]
    have zx : zerosS (word (natBits (l.flatMap Lax429075.Encoding.encodeNat)))
        (l.flatMap Lax429075.Encoding.encodeNat).length = l.length := by
      rw [← natBits_length, natBits_flatMap, count_encode]
    rw [dx, zx] at gok
    rw [dx] at cond
    refine ⟨l, vtx (word l), graphOf _ _ gok, rfl, encodes_of gok, ?_⟩
    by_cases hn : vtx (word l) = 0
    · exact Or.inl hn
    obtain ⟨lab, t⟩ := tree_of_cert (G := graphOf _ _ gok) (fun _ _ => Iff.rfl)
      (cond.resolve_left hn) (Nat.pos_of_ne_zero hn)
    exact Or.inr (Model.validFor_of_tree t (Nat.pos_of_ne_zero hn))

end Lax334601Proofs.Member
