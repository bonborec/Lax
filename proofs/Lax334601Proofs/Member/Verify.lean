import Lax334601Proofs.Member.Spec
import Lax334601Proofs.Ram.Tools

/-!
The machine evaluates the verifier. Sequences readable at computed positions, bounded
quantifiers and unary decoding give tests for the certificate conditions and the graph checks.
-/

namespace Lax334601Proofs.Machine

set_option autoImplicit false

variable {α β γ : Type} {X : Context α} {Y : Context β} {π : β → α}

/-- A sequence readable at any computed position, in any extension. -/
structure Seq (X : Context α) (s : α → ℕ → ℕ) : Prop where
  get : ∀ {β : Type} {Y : Context β} {π : β → α}, Extends Y X π →
    ∀ {i : β → ℕ}, Calc Y i → Calc Y (fun b => s (π b) (i b))

/-- A relation testable at any computed pair, in any extension. -/
structure Rel2 (X : Context α) (E : α → ℕ → ℕ → Prop) : Prop where
  get : ∀ {β : Type} {Y : Context β} {π : β → α}, Extends Y X π →
    ∀ {u v : β → ℕ}, Calc Y u → Calc Y v → Test Y (fun b => E (π b) (u b) (v b))

theorem Seq.lift {s : α → ℕ → ℕ} (h : Seq X s) (e : Extends Y X π) :
    Seq Y (fun b => s (π b)) :=
  ⟨fun {_ _ _} e' {_} hi => h.get (e.trans e') hi⟩

theorem Seq.at {s : α → ℕ → ℕ} {i : α → ℕ} (h : Seq X s) (hi : Calc X i) :
    Calc X (fun a => s a (i a)) :=
  h.get (Extends.refl X) hi

theorem Rel2.lift {E : α → ℕ → ℕ → Prop} (h : Rel2 X E) (e : Extends Y X π) :
    Rel2 Y (fun b => E (π b)) :=
  ⟨fun {_ _ _} e' {_ _} hu hv => h.get (e.trans e') hu hv⟩

theorem Rel2.at {E : α → ℕ → ℕ → Prop} {u v : α → ℕ} (h : Rel2 X E) (hu : Calc X u)
    (hv : Calc X v) : Test X (fun a => E a (u a) (v a)) :=
  h.get (Extends.refl X) hu hv

theorem total_eq_zero {g : ℕ → ℕ} {n : ℕ} : total g n = 0 ↔ ∀ i < n, g i = 0 := by
  unfold total
  rw [List.sum_eq_zero_iff]
  simp

/-- A bounded universal quantifier. -/
theorem Test.all {f : α → ℕ} (hf : Calc X f) (P : α → ℕ → Prop)
    (body : ∀ {β : Type} {Y : Context β} {π : β → α}, Extends Y X π →
      ∀ {i : β → ℕ}, Calc Y i → (∀ b, i b < f (π b)) → Test Y (fun b => P (π b) (i b))) :
    Test X (fun a => ∀ i < f a, P a i) := by
  have h := hf.sum (fun a i => flag (¬ P a i)) (by intro _ _ _ e _ hi lt; exact (body e hi lt).not)
  refine (h.eq (Calc.const X 0)).congr fun a => ?_
  rw [total_eq_zero]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  by_cases hp : P a i <;> simp [hp]

/-- A bounded existential quantifier. -/
theorem Test.any {f : α → ℕ} (hf : Calc X f) (P : α → ℕ → Prop)
    (body : ∀ {β : Type} {Y : Context β} {π : β → α}, Extends Y X π →
      ∀ {i : β → ℕ}, Calc Y i → (∀ b, i b < f (π b)) → Test Y (fun b => P (π b) (i b))) :
    Test X (fun a => ∃ i < f a, P a i) :=
  (Test.all hf (fun a i => ¬ P a i) (by intro _ _ _ e _ hi lt; exact (body e hi lt).not)).not.congr fun a => by
    push Not; rfl

theorem Seq.zerosS {s : α → ℕ → ℕ} (h : Seq X s) : Seq X (fun a p => Member.zerosS (s a) p) :=
  ⟨fun {_ _ π} e {_} hp => hp.sum (fun b i => 1 - s (π b) i) fun {_ _ _} e' {_} hi _ =>
    (Calc.const _ 1).sub ((h.lift e).get e' hi)⟩

theorem Seq.decS {s : α → ℕ → ℕ} {L : α → ℕ} (h : Seq X s) (hL : Calc X L) :
    Seq X (fun a j => Member.decS (s a) (L a) j) := by
  refine ⟨fun {β Y π} e {j} hj => ?_⟩
  refine (hL.lift e).sum (fun b i => if Member.zerosS (s (π b)) i = j b then s (π b) i else 0)
    fun {_ _ _} e' {_} hi _ => ?_
  exact ((((h.lift e).zerosS.lift e').at hi).eq (hj.lift e')).ite ((h.lift e).get e' hi)
    (Calc.const _ 0)

theorem Seq.shift {s : α → ℕ → ℕ} {f : α → ℕ} (h : Seq X s) (hf : Calc X f) :
    Seq X (fun a i => s a (f a + i)) :=
  ⟨fun {_ _ _} e {_} hi => h.get e ((hf.lift e).add hi)⟩

theorem Test.iff' {p q : α → Prop} (hp : Test X p) (hq : Test X q) :
    Test X (fun a => p a ↔ q a) :=
  ((hp.imp hq).and (hq.imp hp)).congr fun _ => iff_def.symm

end Lax334601Proofs.Machine

namespace Lax334601Proofs.Member

set_option autoImplicit false

open Machine

variable {α β γ : Type} {X : Context α} {Y : Context β} {π : β → α}

/-- The data of a certificate check, available to the machine. -/
structure Env (X : Context α) (n : α → ℕ) (c : α → ℕ → ℕ) (k : α → ℕ)
    (E : α → ℕ → ℕ → Prop) : Prop where
  n : Calc X n
  c : Seq X c
  k : Calc X k
  E : Rel2 X E

variable {n : α → ℕ} {c : α → ℕ → ℕ} {k : α → ℕ} {E : α → ℕ → ℕ → Prop}

theorem Env.lift (H : Env X n c k E) (e : Extends Y X π) :
    Env Y (fun b => n (π b)) (fun b => c (π b)) (fun b => k (π b)) (fun b => E (π b)) :=
  ⟨H.n.lift e, H.c.lift e, H.k.lift e, H.E.lift e⟩

section
variable (H : Env X n c k E) {t v : α → ℕ} (ht : Calc X t) (hv : Calc X v)
include H ht

theorem Env.base : Calc X (fun a => base (n a) (t a)) :=
  (Calc.const X 1).add (ht.mul ((Calc.const X 3).add ((Calc.const X 3).mul H.n)))

theorem Env.isFork : Test X (fun a => isFork (n a) (c a) (t a)) :=
  (H.c.at (H.base ht)).ne_zero

theorem Env.ch0 : Calc X (fun a => ch0 (n a) (c a) (t a)) :=
  H.c.at ((H.base ht).add (Calc.const X 1))

theorem Env.ch1 : Calc X (fun a => ch1 (n a) (c a) (t a)) :=
  H.c.at ((H.base ht).add (Calc.const X 2))

include hv

theorem Env.mem : Test X (fun a => mem (n a) (c a) (t a) (v a)) :=
  (H.c.at (((H.base ht).add (Calc.const X 3)).add hv)).ne_zero

theorem Env.lab : Calc X (fun a => lab (n a) (c a) (t a) (v a)) :=
  H.c.at ((((H.base ht).add (Calc.const X 3)).add H.n).add hv)

theorem Env.out : Calc X (fun a => out (n a) (c a) (t a) (v a)) :=
  H.c.at ((((H.base ht).add (Calc.const X 3)).add ((Calc.const X 2).mul H.n)).add hv)

end

theorem Env.labS (H : Env X n c k E) {t : α → ℕ} (ht : Calc X t) :
    Machine.Seq X (fun a => Member.lab (n a) (c a) (t a)) :=
  ⟨fun {_ _ _} e {_} hv => (H.lift e).lab (ht.lift e) hv⟩

theorem Env.outS (H : Env X n c k E) {t : α → ℕ} (ht : Calc X t) :
    Machine.Seq X (fun a => Member.out (n a) (c a) (t a)) :=
  ⟨fun {_ _ _} e {_} hv => (H.lift e).out (ht.lift e) hv⟩

theorem Env.refOk (H : Env X n c k E) {s : α → ℕ} {f g : α → ℕ → ℕ} (hs : Calc X s)
    (hf : Machine.Seq X f) (hg : Machine.Seq X g) : Test X (fun a => RefOk (n a) (c a) (s a) (f a) (g a)) := by
  unfold RefOk
  refine Test.all H.n _ fun {_ _ _} e {_} hu _ => Test.all (H.n.lift e) _
    fun {_ _ _} e' {_} hv _ => ?_
  have H' := H.lift (e.trans e')
  have hs' := hs.lift (e.trans e')
  have hu' := hu.lift e'
  exact (H'.mem hs' hu').imp ((H'.mem hs' hv).imp
    ((((hf.lift (e.trans e')).at hu').eq ((hf.lift (e.trans e')).at hv)).imp
      (((hg.lift (e.trans e')).at hu').eq ((hg.lift (e.trans e')).at hv))))

theorem Env.leafOk (H : Env X n c k E) {t : α → ℕ} (ht : Calc X t) :
    Test X (fun a => LeafOk (n a) (c a) (t a)) := by
  unfold LeafOk
  refine Test.all H.n _ fun {_ _ _} e {_} hu _ => Test.all (H.n.lift e) _
    fun {_ _ _} e' {_} hv _ => ?_
  have H' := H.lift (e.trans e')
  have ht' := ht.lift (e.trans e')
  have hu' := hu.lift e'
  exact (H'.mem ht' hu').imp ((H'.mem ht' hv).imp (hu'.eq hv))

theorem Env.crossOk (H : Env X n c k E) {t : α → ℕ} (ht : Calc X t) :
    Test X (fun a => CrossOk (n a) (c a) (E a) (t a)) := by
  unfold CrossOk
  refine Test.all H.n _ fun {_ _ _} e {_} hx _ => Test.all (H.n.lift e) _
    fun {_ _ _} e' {_} hy _ => ?_
  have H' := H.lift (e.trans e')
  have ht' := ht.lift (e.trans e')
  have hx' := hx.lift e'
  have h1 := H'.ch1 ht'
  refine (H'.mem ht' hx').imp ((H'.mem ht' hy).imp ((H'.E.at hx' hy).imp
    (((H'.mem h1 hx').iff' (H'.mem h1 hy).not).imp (((H'.lab ht' hx').eq
      (H'.lab ht' hy)).not.and ?_))))
  refine Test.all H'.n _ fun {_ _ _} f {_} hu _ => Test.all (H'.n.lift f) _
    fun {_ _ _} f' {_} hv _ => ?_
  have H'' := H'.lift (f.trans f')
  have ht'' := ht'.lift (f.trans f')
  have hu' := hu.lift f'
  exact (H''.mem ht'' hu').imp ((H''.mem ht'' hv).imp
    (((H''.lab ht'' hu').eq (H''.lab ht'' (hx'.lift (f.trans f')))).imp
      (((H''.lab ht'' hv).eq (H''.lab ht'' (hy.lift (f.trans f')))).imp (H''.E.at hu' hv))))

theorem Env.forkOk (H : Env X n c k E) {t : α → ℕ} (ht : Calc X t) :
    Test X (fun a => ForkOk (n a) (c a) (E a) (t a)) := by
  unfold ForkOk
  have h0 := H.ch0 ht
  have h1 := H.ch1 ht
  have c0 := H.c.at (Calc.const X 0)
  refine ((((ht.lt h0).and ((h0.lt c0).and ((ht.lt h1).and (h1.lt c0))))).and
    ((Test.all H.n _ fun {_ _ _} e {_} hv _ => ?_).and ((H.refOk h0 (H.outS h0) (H.labS ht)).and
      ((H.refOk h1 (H.outS h1) (H.labS ht)).and (H.crossOk ht)))))
  have H' := H.lift e
  have h0' := h0.lift e
  have h1' := h1.lift e
  exact ((H'.mem (ht.lift e) hv).iff' ((H'.mem h0' hv).or (H'.mem h1' hv))).and
    ((H'.mem h0' hv).and (H'.mem h1' hv)).not

theorem Env.nodeOk (H : Env X n c k E) {t : α → ℕ} (ht : Calc X t) :
    Test X (fun a => NodeOk (n a) (c a) (k a) (E a) (t a)) := by
  unfold NodeOk
  refine ((Test.all H.n _ fun {_ _ _} e {_} hv _ => ?_).and ((H.refOk ht (H.labS ht)
    (H.outS ht)).and (((H.isFork ht).not.imp (H.leafOk ht)).and
      ((H.isFork ht).imp (H.forkOk ht)))))
  have H' := H.lift e
  have ht' := ht.lift e
  exact (H'.mem ht' hv).imp (((H'.lab ht' hv).lt H'.k).and ((H'.out ht' hv).lt H'.k))

theorem Env.certOk (H : Env X n c k E) :
    Test X (fun a => CertOk (n a) (c a) (k a) (E a)) := by
  unfold CertOk
  have c0 := H.c.at (Calc.const X 0)
  exact ((Calc.const X 0).lt c0).and ((Test.all H.n _ fun {_ _ _} e {_} hv _ =>
    (H.lift e).mem (Calc.const _ 0) hv).and (Test.all c0 _ fun {_ _ _} e {_} ht _ =>
      (H.lift e).nodeOk ht))

/-! ## The graph checks and the verifier -/

theorem Seq.rel {e : α → ℕ → ℕ} (h : Machine.Seq X e) : Rel2 X (fun a => Rel (e a)) := by
  refine ⟨fun {_ _ _} f {_ _} hu hv => ?_⟩
  have h' := h.lift f
  unfold Rel edg off tgt vtx
  refine Test.any ((Calc.const _ 2).mul (h'.at (Calc.const _ 1))) _
    fun {_ _ _} g {_} hj _ => ?_
  have h'' := h'.lift g
  have hu' := hu.lift g
  exact ((h''.at ((Calc.const _ 2).add hu')).le hj).and ((hj.lt (h''.at ((Calc.const _ 2).add
    (hu'.add (Calc.const _ 1))))).and ((h''.at (((Calc.const _ 3).add (h''.at (Calc.const _ 0))).add
      hj)).eq (hv.lift g)))

theorem Seq.graphOk {e : α → ℕ → ℕ} {N : α → ℕ} (h : Machine.Seq X e) (hN : Calc X N) :
    Test X (fun a => GraphOk (e a) (N a)) := by
  unfold GraphOk
  have v := h.at (Calc.const X 0)
  have m2 := (Calc.const X 2).mul (h.at (Calc.const X 1))
  have offS : Machine.Seq X (fun a i => off (e a) i) := h.shift (Calc.const X 2)
  have r := Seq.rel h
  refine (hN.eq (((Calc.const X 3).add v).add m2)).and (((offS.at (Calc.const X 0)).eq
    (Calc.const X 0)).and (((offS.at v).eq m2).and ((Test.all v _ fun {_ _ _} f {_} hi _ => ?_).and
      ((Test.all m2 _ fun {_ _ _} f {_} hj _ => ?_).and ((Test.all v _ fun {_ _ _} f {_} hu _ =>
        Test.all (v.lift f) _ fun {_ _ _} f' {_} hw _ => ?_).and
          (Test.all v _ fun {_ _ _} f {_} hu _ => ?_))))))
  · exact ((offS.lift f).at hi).le ((offS.lift f).at (hi.add (Calc.const _ 1)))
  · exact ((h.lift f).at (((Calc.const _ 3).add (v.lift f)).add hj)).lt (v.lift f)
  · exact ((r.lift (f.trans f')).at (hu.lift f') hw).imp ((r.lift (f.trans f')).at hw (hu.lift f'))
  · exact ((r.lift f).at hu hu).not

/-- The input bits, readable at computed positions. -/
theorem inputSeq (X : Context α) : Machine.Seq X (fun a i => word (X.input a) i) :=
  ⟨fun {_ _ _} e {_} hi => hi.input.congr fun b => by rw [e.input]⟩

/-- The machine evaluates the verifier on its input. -/
theorem accept_test (X : Context α) (k : ℕ) : Test X (fun a => Accept k (X.input a)) := by
  have w := inputSeq X
  have lx : Calc X (fun a => lenX (X.input a)) := by
    refine (Calc.length X).sum _ fun {_ _ _} e {_} hi _ => ?_
    exact Test.all (hi.add (Calc.const _ 1)) _ fun {_ _ _} f {_} hj _ =>
      ((w.lift (e.trans f)).at ((Calc.const _ 2).mul hj)).eq (Calc.const _ 0)
  have bx : Machine.Seq X (fun a i => bitX (X.input a) i) :=
    ⟨fun {_ _ _} e {_} hi => (w.lift e).at (((Calc.const _ 2).mul hi).add (Calc.const _ 1))⟩
  have shiftY : Calc X (fun a => 2 * lenX (X.input a) + 1) :=
    ((Calc.const X 2).mul lx).add (Calc.const X 1)
  have byS : Machine.Seq X (fun a i => bitY (X.input a) i) := w.shift shiftY
  have ly : Calc X (fun a => lenY (X.input a)) := (Calc.length X).sub shiftY
  have ent : Machine.Seq X (fun a j => entry (X.input a) j) := bx.decS lx
  have num : Calc X (fun a => entries (X.input a)) := bx.zerosS.at lx
  have ct : Machine.Seq X (fun a j => cert (X.input a) j) := byS.decS ly
  have v := ent.at (Calc.const X 0)
  unfold Accept
  exact (((lx.eq (Calc.const X 0)).or ((bx.at (lx.sub (Calc.const X 1))).eq (Calc.const X 0))).and
    ((Seq.graphOk ent num).and ((v.eq (Calc.const X 0)).or
      (Env.certOk ⟨v, ct, Calc.const X k, Seq.rel ent⟩))))

end Lax334601Proofs.Member
