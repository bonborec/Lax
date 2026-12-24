import Lax334601Proofs.Member.Cert
import Lax334601Proofs.Ram.Calculus

/-!
Completeness of certificates: every partition tree on a nonempty vertex set is described by
fewer than twice as many nodes as vertices. Empty restrictions are skipped, relabelings are
merged into the outer labels, and the two subtrees of a fork are placed one after the other.
-/

namespace Lax334601Proofs.Member

set_option autoImplicit false

open Lax334601Proofs.CW7

/-- A node of a certificate. -/
structure Node (n k : ℕ) where
  fork : Bool
  a : ℕ
  b : ℕ
  mem : Fin n → Bool
  lab : Fin n → Fin k
  out : Fin n → Fin k

section Build
variable {n k : ℕ} (G : SimpleGraph (Fin n))

def Node.shift (o : ℕ) (x : Node n k) : Node n k := { x with a := x.a + o, b := x.b + o }

@[simp] theorem Node.shift_mem (o : ℕ) (x : Node n k) : (x.shift o).mem = x.mem := rfl
@[simp] theorem Node.shift_out (o : ℕ) (x : Node n k) : (x.shift o).out = x.out := rfl

/-- The conditions at node `t`, with node `x`, of a family of `s` nodes. -/
def NodeGood (N : ℕ → Node n k) (s t : ℕ) (x : Node n k) : Prop :=
  (x.a < s ∧ x.b < s) ∧ Refines (fun v => x.mem v = true) x.lab x.out ∧
  (x.fork = false → ∀ u v, x.mem u = true → x.mem v = true → u = v) ∧
  (x.fork = true → (t < x.a ∧ x.a < s ∧ t < x.b ∧ x.b < s) ∧
    (∀ v, (x.mem v = true ↔ (N x.a).mem v = true ∨ (N x.b).mem v = true) ∧
      ¬ ((N x.a).mem v = true ∧ (N x.b).mem v = true)) ∧
    Refines (fun v => (N x.a).mem v = true) (N x.a).out x.lab ∧
    Refines (fun v => (N x.b).mem v = true) (N x.b).out x.lab ∧
    Cross G.Adj (fun v => x.mem v = true) x.lab (N x.b).mem)

def Good (N : ℕ → Node n k) (s : ℕ) : Prop := ∀ t < s, NodeGood G N s t (N t)

variable {G}

theorem NodeGood.embed {N M : ℕ → Node n k} {s s' o t : ℕ}
    (hM : ∀ j < s, M (j + o) = (N j).shift o) (hs : o + s ≤ s') {x : Node n k}
    (h : NodeGood G N s t x) : NodeGood G M s' (t + o) (x.shift o) := by
  obtain ⟨⟨ha, hb⟩, r, leaf, fork⟩ := h
  refine ⟨⟨by simp only [Node.shift]; omega, by simp only [Node.shift]; omega⟩, r, leaf,
    fun hf => ?_⟩
  obtain ⟨⟨a1, a2, b1, b2⟩, rest⟩ := fork hf
  simp only [Node.shift, hM _ a2, hM _ b2]
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, rest⟩

theorem Good.embed {N M : ℕ → Node n k} {s s' o : ℕ} (h : Good G N s)
    (hM : ∀ j < s, M (j + o) = (N j).shift o) (hs : o + s ≤ s') {t : ℕ} (ht : t < s) :
    NodeGood G M s' (t + o) (M (t + o)) := by
  rw [hM t ht]; exact (h t ht).embed hM hs

open Classical in
noncomputable def card (P : Fin n → Prop) : ℕ := (Finset.univ.filter P).card

theorem card_pos {P : Fin n → Prop} (h : ∃ x, P x) : 0 < card P := by
  classical
  obtain ⟨x, hx⟩ := h
  exact Finset.card_pos.mpr ⟨x, by simp [hx]⟩

theorem card_split (P : Fin n → Prop) (s : Fin n → Bool) :
    card (fun x => P x ∧ s x = false) + card (fun x => P x ∧ s x = true) = card P := by
  classical
  unfold card
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter P)
    (fun x => s x = false)]
  simp only [Finset.filter_filter, Bool.not_eq_false]
  convert rfl using 3 <;> ext <;> simp

/-- Every partition tree on a nonempty set is described by a good family of nodes. -/
theorem build {P : Fin n → Prop} {l : Fin n → Fin k} (t : Tree G.Adj P l) :
    (∃ x, P x) → ∃ (N : ℕ → Node n k) (s : ℕ), Good G N s ∧ 0 < s ∧
      (∀ v, (N 0).mem v = true ↔ P v) ∧ (N 0).out = l ∧ s + 1 ≤ 2 * card P := by
  classical
  induction t with
  | leaf P l h =>
    intro ne
    refine ⟨fun _ => ⟨false, 0, 0, fun v => decide (P v), l, l⟩, 1, ?_, one_pos,
      fun v => by simp, rfl, by have := card_pos ne; omega⟩
    intro t _
    refine ⟨⟨Nat.one_pos, Nat.one_pos⟩, fun _ _ _ _ e => e, fun _ u v hu hv => h (by simpa using hu) (by simpa using hv),
      fun hf => absurd hf (by simp)⟩
  | map t l' hr ih =>
    intro ne
    obtain ⟨N, s, good, pos, mem0, out0, size⟩ := ih ne
    let M : ℕ → Node n k := fun j => if j = 0 then { N 0 with out := l' } else N j
    have M0 : M 0 = { N 0 with out := l' } := if_pos rfl
    have Mj (j : ℕ) (hj : j ≠ 0) : M j = N j := if_neg hj
    refine ⟨M, s, ?_, pos, by rw [M0]; exact mem0, by rw [M0], size⟩
    intro j hj
    obtain ⟨ab, r, leaf, fork⟩ := good j hj
    have kids (hf : (N j).fork = true) : M (N j).a = N (N j).a ∧ M (N j).b = N (N j).b :=
      ⟨Mj _ (by have := (fork hf).1.1; omega), Mj _ (by have := (fork hf).1.2.2.1; omega)⟩
    by_cases j0 : j = 0
    · subst j0
      rw [M0]
      refine ⟨ab, ?_, leaf, fun hf => ?_⟩
      · intro u v hu hv e
        rw [out0] at r
        exact hr ((mem0 u).mp hu) ((mem0 v).mp hv) (r hu hv e)
      · simp only at hf ⊢
        rw [(kids hf).1, (kids hf).2]
        exact fork hf
    · rw [Mj j j0]
      refine ⟨ab, r, leaf, fun hf => ?_⟩
      rw [(kids hf).1, (kids hf).2]
      exact fork hf
  | fork P l s hc t ih =>
    intro ne
    by_cases e0 : ∃ x, P x ∧ s x = false
    · by_cases e1 : ∃ x, P x ∧ s x = true
      · obtain ⟨N0, s0, g0, p0, m0, o0, z0⟩ := ih false e0
        obtain ⟨N1, s1, g1, p1, m1, o1, z1⟩ := ih true e1
        have split := card_split P s
        let root : Node n k := ⟨true, 1, 1 + s0, fun v => decide (P v), l, l⟩
        let M : ℕ → Node n k := fun j =>
          if j = 0 then root else if j ≤ s0 then (N0 (j - 1)).shift 1
          else (N1 (j - 1 - s0)).shift (1 + s0)
        have M0 : M 0 = root := rfl
        have rm (v : Fin n) : root.mem v = true ↔ P v := by simp [root]
        have h0 : ∀ j < s0, M (j + 1) = (N0 j).shift 1 := by
          intro j hj
          simp only [M, if_neg (Nat.succ_ne_zero j), if_pos (show j + 1 ≤ s0 by omega),
            Nat.add_sub_cancel]
        have h1 : ∀ j < s1, M (j + (1 + s0)) = (N1 j).shift (1 + s0) := by
          intro j hj
          simp only [M, if_neg (show j + (1 + s0) ≠ 0 by omega),
            if_neg (show ¬ j + (1 + s0) ≤ s0 by omega)]
          congr 2; omega
        have ma : M 1 = (N0 0).shift 1 := h0 0 p0
        have mb : M (1 + s0) = (N1 0).shift (1 + s0) := by
          simpa using h1 0 p1
        clear_value M
        refine ⟨M, 1 + s0 + s1, ?_, by omega, fun v => by simp [M0, root],
          by simp [M0, root], by omega⟩
        intro j hj
        by_cases j0 : j = 0
        · subst j0
          rw [M0]
          refine ⟨⟨show 1 < _ by omega, show 1 + s0 < _ by omega⟩, fun _ _ _ _ e => e,
            fun h => absurd h (by simp), fun _ => ?_⟩
          show (_ ∧ _ ∧ _ ∧ _) ∧ _
          rw [show root.a = 1 from rfl, show root.b = 1 + s0 from rfl, ma, mb, Node.shift_mem, Node.shift_mem, Node.shift_out, Node.shift_out]
          refine ⟨⟨by omega, by omega, by omega, by omega⟩, fun v => ?_, ?_, ?_, ?_⟩
          · rw [m0, m1, rm]
            cases hs : s v <;> simp [hs]
          · intro u v _ _ e; rw [o0] at e; exact e
          · intro u v _ _ e; rw [o1] at e; exact e
          · intro x y px py adj ne
            have := hc ((rm x).mp px) ((rm y).mp py) adj
            have px' : P x := (rm x).mp px
            have py' : P y := (rm y).mp py
            have eq (v : Fin n) (pv : P v) : (N1 0).mem v = s v := by
              have := m1 v; cases h : (N1 0).mem v <;> cases h' : s v <;> simp_all
            rw [eq x px', eq y py'] at ne
            obtain ⟨d1, d2⟩ := this ne
            exact ⟨d1, fun u v pu pv => d2 ((rm u).mp pu) ((rm v).mp pv)⟩
        · by_cases js : j ≤ s0
          · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            exact g0.embed h0 (by omega) (by omega)
          · obtain ⟨i, rfl⟩ : ∃ i, j = i + (1 + s0) := ⟨j - 1 - s0, by omega⟩
            exact g1.embed h1 (by omega) (by omega)
      · push Not at e1
        obtain ⟨N, s', g, p, m, o, z⟩ := ih false e0
        refine ⟨N, s', g, p, fun v => ?_, o, ?_⟩
        · rw [m]
          constructor
          · exact fun h => h.1
          · intro h; refine ⟨h, ?_⟩; have := e1 v h; cases hs : s v <;> simp_all
        · have := card_split P s
          omega
    · push Not at e0
      have e1 : ∃ x, P x ∧ s x = true := by
        obtain ⟨x, px⟩ := ne
        exact ⟨x, px, by have := e0 x px; cases hs : s x <;> simp_all⟩
      obtain ⟨N, s', g, p, m, o, z⟩ := ih true e1
      refine ⟨N, s', g, p, fun v => ?_, o, ?_⟩
      · rw [m]
        constructor
        · exact fun h => h.1
        · intro h; refine ⟨h, ?_⟩; have := e0 v h; cases hs : s v <;> simp_all
      · have := card_split P s
        omega

end Build

/-! ## The certificate list -/

section List
variable {n k : ℕ}

def Node.code (x : Node n k) : List ℕ :=
  [x.fork.toNat, x.a, x.b] ++ ((List.finRange n).map (fun v => (x.mem v).toNat) ++
    ((List.finRange n).map (fun v => (x.lab v : ℕ)) ++
      (List.finRange n).map (fun v => (x.out v : ℕ))))

theorem Node.code_length (x : Node n k) : x.code.length = 3 + 3 * n := by
  simp [Node.code]; omega

/-- The list of a family of `s` nodes. -/
def certList (N : ℕ → Node n k) (s : ℕ) : List ℕ := s :: (List.range s).flatMap fun t => (N t).code

theorem blocks_get {L : ℕ → List ℕ} {w : ℕ} (hw : ∀ t, (L t).length = w) :
    ∀ s t i, t < s → i < w → ((List.range s).flatMap L)[t * w + i]? = (L t)[i]? := by
  intro s
  induction s with
  | zero => intro t _ ht; omega
  | succ s ih =>
    intro t i ht hi
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have len : ((List.range s).flatMap L).length = s * w := by
      rw [List.length_flatMap]
      simp only [hw, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    by_cases hts : t < s
    · have : (t + 1) * w ≤ s * w := Nat.mul_le_mul_right _ hts
      rw [List.getElem?_append_left (by rw [len, Nat.succ_mul] at *; omega), ih t i hts hi]
    · obtain rfl : t = s := by omega
      rw [List.getElem?_append_right (by rw [len]; omega), len, Nat.add_sub_cancel_left]

theorem certList_get (N : ℕ → Node n k) (s : ℕ) {t i : ℕ} (ht : t < s) (hi : i < 3 + 3 * n) :
    Machine.word (certList N s) (base n t + i) = Machine.word (N t).code i := by
  unfold Machine.word certList base
  rw [show 1 + t * (3 + 3 * n) + i = (t * (3 + 3 * n) + i) + 1 by omega,
    List.getElem?_cons_succ, blocks_get (fun t => Node.code_length (N t)) s t i ht hi]

theorem code_get (x : Node n k) :
    Machine.word x.code 0 = x.fork.toNat ∧ Machine.word x.code 1 = x.a ∧
    Machine.word x.code 2 = x.b ∧
    ∀ v : Fin n, Machine.word x.code (3 + v) = (x.mem v).toNat ∧
      Machine.word x.code (3 + n + v) = x.lab v ∧
      Machine.word x.code (3 + 2 * n + v) = x.out v := by
  refine ⟨rfl, rfl, rfl, fun v => ?_⟩
  have hv := v.isLt
  unfold Machine.word Node.code
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp)]
    simp
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_left (by simp; omega)]
    simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange,
      List.getElem?_map]
    rw [show 3 + n + ↑v - (0 + 1 + 1 + 1) - n = v by omega]
    simp
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by simp; omega)]
    simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange,
      List.getElem?_map]
    rw [show 3 + 2 * n + ↑v - (0 + 1 + 1 + 1) - n - n = v by omega]
    simp

variable {G : SimpleGraph (Fin n)} {E : ℕ → ℕ → Prop}

/-- A good family of nodes gives a valid certificate. -/
theorem certOk_of_good {N : ℕ → Node n k} {s : ℕ} (h : Good G N s) (pos : 0 < s)
    (root : ∀ v, (N 0).mem v = true) (hE : ∀ u v : Fin n, G.Adj u v ↔ E u v) :
    CertOk n (Machine.word (certList N s)) k E := by
  set c := Machine.word (certList N s)
  have c0 : c 0 = s := rfl
  have get (t : ℕ) (ht : t < s) :
      (isFork n c t ↔ (N t).fork = true) ∧ ch0 n c t = (N t).a ∧ ch1 n c t = (N t).b ∧
      ∀ v : Fin n, (mem n c t v ↔ (N t).mem v = true) ∧ lab n c t v = (N t).lab v ∧
        out n c t v = (N t).out v := by
    obtain ⟨g0, g1, g2, gv⟩ := code_get (N t)
    have e (i : ℕ) (hi : i < 3 + 3 * n) : c (base n t + i) = Machine.word (N t).code i :=
      certList_get N s ht hi
    refine ⟨?_, ?_, ?_, fun v => ?_⟩
    · unfold isFork; rw [show base n t = base n t + 0 from rfl, e 0 (by omega), g0]
      cases (N t).fork <;> simp
    · unfold ch0; rw [e 1 (by omega), g1]
    · unfold ch1; rw [e 2 (by omega), g2]
    · have hv := v.isLt
      obtain ⟨m, l, o⟩ := gv v
      unfold mem lab out
      rw [Nat.add_assoc, e _ (by omega), m, show base n t + 3 + n + v = base n t + (3 + n + v)
        by omega, e _ (by omega), l, show base n t + 3 + 2 * n + v = base n t + (3 + 2 * n + v)
        by omega, e _ (by omega), o]
      refine ⟨?_, rfl, rfl⟩
      cases (N t).mem v <;> simp
  -- Statements about vertices below `n`.
  have mv (t : ℕ) (ht : t < s) (v : ℕ) (hv : v < n) :
      mem n c t v ↔ (N t).mem ⟨v, hv⟩ = true := ((get t ht).2.2.2 ⟨v, hv⟩).1
  have lv (t : ℕ) (ht : t < s) (v : ℕ) (hv : v < n) :
      lab n c t v = (N t).lab ⟨v, hv⟩ := ((get t ht).2.2.2 ⟨v, hv⟩).2.1
  have ov (t : ℕ) (ht : t < s) (v : ℕ) (hv : v < n) :
      out n c t v = (N t).out ⟨v, hv⟩ := ((get t ht).2.2.2 ⟨v, hv⟩).2.2
  refine ⟨pos, fun v hv => (mv 0 pos v hv).mpr (root _), fun t ht => ?_⟩
  obtain ⟨gf, ga, gb, -⟩ := get t ht
  obtain ⟨-, r, leaf, fork⟩ := h t ht
  refine ⟨fun v hv _ => ⟨by rw [lv t ht v hv]; exact Fin.isLt _,
      by rw [ov t ht v hv]; exact Fin.isLt _⟩, ?_, ?_, ?_⟩
  · intro u hu v hv mu mv' e
    rw [lv t ht u hu, lv t ht v hv, Fin.val_inj] at e
    rw [ov t ht u hu, ov t ht v hv, Fin.val_inj]
    exact r ((mv t ht u hu).mp mu) ((mv t ht v hv).mp mv') e
  · intro nf u hu v hv mu mv'
    have := leaf (by cases hf : (N t).fork <;> simp_all) ⟨u, hu⟩ ⟨v, hv⟩
      ((mv t ht u hu).mp mu) ((mv t ht v hv).mp mv')
    exact congrArg Fin.val this
  · intro isf
    obtain ⟨⟨a1, a2, b1, b2⟩, part, ra, rb, cross⟩ := fork (gf.mp isf)
    unfold ForkOk RefOk CrossOk
    rw [ga, gb, c0]
    refine ⟨⟨a1, a2, b1, b2⟩, fun v hv => ?_, ?_, ?_, ?_⟩
    · rw [mv t ht v hv, mv _ a2 v hv, mv _ b2 v hv]
      exact part ⟨v, hv⟩
    · intro u hu v hv mu mv' e
      rw [ov _ a2 u hu, ov _ a2 v hv, Fin.val_inj] at e
      rw [lv t ht u hu, lv t ht v hv, Fin.val_inj]
      exact ra ((mv _ a2 u hu).mp mu) ((mv _ a2 v hv).mp mv') e
    · intro u hu v hv mu mv' e
      rw [ov _ b2 u hu, ov _ b2 v hv, Fin.val_inj] at e
      rw [lv t ht u hu, lv t ht v hv, Fin.val_inj]
      exact rb ((mv _ b2 u hu).mp mu) ((mv _ b2 v hv).mp mv') e
    · intro x hx y hy mx my exy ne
      rw [mv _ b2 x hx, mv _ b2 y hy] at ne
      have ne' : (N (N t).b).mem ⟨x, hx⟩ ≠ (N (N t).b).mem ⟨y, hy⟩ := by
        cases h1 : (N (N t).b).mem ⟨x, hx⟩ <;> cases h2 : (N (N t).b).mem ⟨y, hy⟩ <;> simp_all
      obtain ⟨d1, d2⟩ := cross ((mv t ht x hx).mp mx) ((mv t ht y hy).mp my)
        ((hE ⟨x, hx⟩ ⟨y, hy⟩).mpr exy) ne'
      refine ⟨by rw [lv t ht x hx, lv t ht y hy]; exact fun e => d1 (Fin.ext e), ?_⟩
      intro u hu v hv mu mv' eu ev
      rw [lv t ht u hu, lv t ht x hx, Fin.val_inj] at eu
      rw [lv t ht v hv, lv t ht y hy, Fin.val_inj] at ev
      exact (hE ⟨u, hu⟩ ⟨v, hv⟩).mp (d2 ((mv t ht u hu).mp mu) ((mv t ht v hv).mp mv') eu ev)

end List

end Lax334601Proofs.Member
