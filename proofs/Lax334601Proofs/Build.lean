import Lax334601Proofs.Expression
import Mathlib.Logic.Equiv.Fintype

namespace Lax334601Proofs.Build

set_option genSizeOfSpec false
set_option genInjectivity false

open Lax271696.CliqueExpr Expression

abbrev Label := Fin 17

/-- Vertices of a fixed graph can be described by convenient names during construction. -/
structure World (V : Type) where
  n : ℕ
  name : Fin n → V
  inj : Function.Injective name
  edge : V → V → Prop
  symm : ∀ {x y}, edge x y → edge y x
  irrefl : ∀ x, ¬edge x x

variable {V T U D : Type} {W : World V} {s t : V → Prop} {e : Expr W.n 17}
  {l m : V → Label} {c : V → T} {d : V → D}

/-- An intermediate expression has only edges of the intended graph. -/
structure Partial (W : World V) (s : V → Prop) (l : V → Label) (e : Expr W.n 17) : Prop where
  valid : Valid e
  mem : ∀ i, i ∈ verts e ↔ s (W.name i)
  color : ∀ i, s (W.name i) → i ∈ cls e (l (W.name i))
  sub : ∀ i j, (graph e).Adj i j → W.edge (W.name i) (W.name j)

structure Real (W : World V) (s : V → Prop) (l : V → Label) (e : Expr W.n 17) : Prop
    extends Partial W s l e where
  complete : ∀ i j, s (W.name i) → s (W.name j) → W.edge (W.name i) (W.name j) → (graph e).Adj i j

def Factors (s : V → Prop) (c : V → T) (d : V → D) :=
  ∀ x y, s x → s y → c x = c y → d x = d y

/-- The subgraph on s is constructible with every coloring obtained by merging
some of the classes specified by c. Empty subgraphs need no expression. -/
def Can (W : World V) (s : V → Prop) (c : V → T) :=
  ∀ l : V → Label, Factors s c l → (∃ i, s (W.name i)) → ∃ e, Real W s l e

theorem Partial.cls_iff (h : Partial W s l e) (i : Fin W.n) (a : Label) :
    i ∈ cls e a ↔ s (W.name i) ∧ l (W.name i) = a := by
  constructor
  · intro hi
    have hs := (h.mem i).mp (class_mem e a hi)
    exact ⟨hs, unique_color h.valid (h.color i hs) hi⟩
  · rintro ⟨hs,rfl⟩
    exact h.color i hs

theorem Real.rename (h : Real W s l e) (a b : Label) :
    Real W s (fun x => if l x = a then b else l x) (.relabel a b e) where
  valid := ⟨h.valid.nodup,h.valid.ops⟩
  mem := h.mem
  color i hi := by
    have hc := h.color i hi
    simp only [cls]
    split_ifs <;> (try simp only [Finset.mem_union]) <;> grind
  sub := h.sub
  complete := h.complete

theorem Real.change (h : Real W s l e) (eq : ∀ x, s x → l x = m x) : Real W s m e where
  valid := h.valid
  mem := h.mem
  color i hi := by rw [← eq _ hi]; exact h.color i hi
  sub := h.sub
  complete := h.complete

/-- Idempotent maps can be implemented by a sequence of releases. -/
theorem Real.release (h : Real W s l e) (r : Label → Label) (hr : ∀ i, r (r i) = r i) :
    ∃ e', Real W s (fun x => r (l x)) e' := by
  have aux (u : Finset Label) :
      ∃ e', Real W s (fun x => if l x ∈ u then r (l x) else l x) e' := by
    induction u using Finset.induction_on with
    | empty => exact ⟨e,h.change fun x _ => by simp⟩
    | @insert a u _ ih =>
      obtain ⟨e',h'⟩ := ih
      refine ⟨_,(h'.rename a (r a)).change ?_⟩
      intro x _
      simp only [Finset.mem_insert]
      have := hr (l x)
      split_ifs <;> grind
  obtain ⟨u,hu⟩ := aux Finset.univ
  exact ⟨u,hu.change (by simp)⟩


/-- Reserve the desired output label for one input label in each surviving class. -/
theorem reserve (f : Label → Label) :
    ∃ (p : Equiv.Perm Label) (r : Label → Label),
      (∀ i, r (r i) = r i) ∧ ∀ i, r (p i) = f i := by
  let g (i : Set.range f) := i.property.choose
  have spec (i : Set.range f) : f (g i) = i.val := i.property.choose_spec
  have inj : Function.Injective g := fun i j eq =>
    Subtype.ext ((spec i).symm.trans ((congrArg f eq).trans (spec j)))
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair g Subtype.val inj Subtype.val_injective
  let r : Label → Label := fun i => f (p.symm i)
  have fixed (i : Set.range f) : r i.val = i.val := by
    change f (p.symm i.val) = _
    rw [← hp i,p.symm_apply_apply,spec,hp]
  exact ⟨p,r,fun i => fixed ⟨_,p.symm i,rfl⟩,fun i => by simp [r]⟩

theorem factor {l : V → Label} (h : Factors s l m) :
    ∃ f : Label → Label, ∀ x, s x → f (l x) = m x := by
  classical
  let q (i : Label) := ∃ x, s x ∧ l x = i
  refine ⟨fun i => if a : q i then m a.choose else 0,?_⟩
  intro x hx
  have a : q (l x) := ⟨x,hx,rfl⟩
  dsimp only
  rw [dif_pos a]
  exact h _ _ a.choose_spec.1 hx a.choose_spec.2

theorem Partial.join (h : Partial W s l e) {a b : Label} (hne : a ≠ b)
    (all : ∀ i j, i ∈ cls e a → j ∈ cls e b → W.edge (W.name i) (W.name j)) :
    Partial W s l (.addEdges a b e) where
  valid := ⟨h.valid.nodup,Bool.and_eq_true_iff.mpr ⟨by simpa using hne,h.valid.ops⟩⟩
  mem := h.mem
  color := h.color
  sub i j he := by
    simp only [graph, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj] at he
    rcases he with he | ⟨_,⟨ha,hb⟩|⟨hb,ha⟩⟩
    · exact h.sub _ _ he
    · exact all _ _ ha hb
    · exact W.symm (all _ _ hb ha)

def Whole (W : World V) (s : V → Prop) (l : V → Label) (i j : Fin W.n) :=
  ∀ x y, s x → s y → l x = l (W.name i) → l y = l (W.name j) → W.edge x y

theorem Partial.fill (h : Partial W s l e) (u : Finset (Fin W.n × Fin W.n)) :
    ∃ e', Partial W s l e' ∧ graph e ≤ graph e' ∧
      ∀ i j, (i,j) ∈ u → s (W.name i) → s (W.name j) → Whole W s l i j → (graph e').Adj i j := by
  classical
  induction u using Finset.induction_on with
  | empty => exact ⟨e,h,le_rfl,by simp⟩
  | @insert p u _ ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨e',h',sub,done⟩ := ih
    by_cases ok : s (W.name i) ∧ s (W.name j) ∧ Whole W s l i j
    · obtain ⟨hi,hj,all⟩ := ok
      have ne : l (W.name i) ≠ l (W.name j) :=
        fun eq => W.irrefl _ (all _ _ hi hi rfl eq)
      refine ⟨_,h'.join ne ?_,fun _ _ he => Or.inl (sub he),?_⟩
      · intro x y hx hy
        obtain ⟨sx,ex⟩ := (h'.cls_iff _ _).mp hx
        obtain ⟨sy,ey⟩ := (h'.cls_iff _ _).mp hy
        exact all _ _ sx sy ex ey
      · intro a b hab ha hb prod
        rcases Finset.mem_insert.mp hab with hpair | hu
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
          have diff : a ≠ b := fun eq => ne (by rw [eq])
          simp [graph,SimpleGraph.fromRel,diff,h'.color a ha,h'.color b hb]
        · exact Or.inl (done _ _ hu ha hb prod)
    · refine ⟨e',h',sub,?_⟩
      intro a b hab ha hb prod
      rcases Finset.mem_insert.mp hab with hpair | hu
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
        exact (ok ⟨ha,hb,prod⟩).elim
      · exact done _ _ hu ha hb prod

theorem Real.union {e' : Expr W.n 17} (a : Real W s l e) (b : Real W t l e')
    (disj : ∀ x, s x → t x → False) :
    Partial W (fun x => s x ∨ t x) l (.union e e') where
  valid := by
    refine ⟨List.nodup_append.mpr ⟨a.valid.nodup,b.valid.nodup,?_⟩,
      Bool.and_eq_true_iff.mpr ⟨a.valid.ops,b.valid.ops⟩⟩
    rintro i hi j hj rfl
    exact disj _ ((a.mem _).mp ((mem_leaf _).mpr hi)) ((b.mem _).mp ((mem_leaf _).mpr hj))
  mem i := by simp [verts,a.mem,b.mem]
  color i hi := Finset.mem_union.mpr (hi.imp (a.color i) (b.color i))
  sub i j he := he.elim (a.sub i j) (b.sub i j)

def Compatible (W : World V) (s t : V → Prop) (c : V → T) :=
  ∀ x y, s x → t y → W.edge x y →
    ∀ a b, (s a ∨ t a) → (s b ∨ t b) → c a = c x → c b = c y → W.edge a b

theorem Can.combine (a : Can W s c) (b : Can W t d) (disj : ∀ x, s x → t x → False)
    (fl : Factors s c l) (fr : Factors t d l)
    (comp : Compatible W s t l) (ne : ∃ i, s (W.name i) ∨ t (W.name i)) :
    ∃ e, Real W (fun x => s x ∨ t x) l e := by
  by_cases ha : ∃ i, s (W.name i)
  · obtain ⟨e,he⟩ := a _ fl ha
    by_cases hb : ∃ i, t (W.name i)
    · obtain ⟨e',he'⟩ := b _ fr hb
      obtain ⟨u,hu,sub,done⟩ := (he.union he' disj).fill Finset.univ
      refine ⟨u,hu,?_⟩
      intro i j hi hj adj
      rcases hi with hi|hi <;> rcases hj with hj|hj
      · exact sub (Or.inl (he.complete _ _ hi hj adj))
      · exact done i j (Finset.mem_univ _) (.inl hi) (.inr hj) (comp _ _ hi hj adj)
      · exact (done j i (Finset.mem_univ _) (.inl hj) (.inr hi)
          (comp _ _ hj hi (W.symm adj))).symm
      · exact sub (Or.inr (he'.complete _ _ hi hj adj))
    · have ht (i) : ¬t (W.name i) := fun h => hb ⟨i,h⟩
      refine ⟨e,⟨he.valid,fun i => by simp [he.mem,ht],?_,he.sub⟩,?_⟩
      · exact fun i hi => he.color i (hi.resolve_right (ht i))
      · exact fun i j hi hj => he.complete i j (hi.resolve_right (ht i)) (hj.resolve_right (ht j))
  · have hs (i) : ¬s (W.name i) := fun h => ha ⟨i,h⟩
    obtain ⟨i,hi⟩ := ne
    obtain ⟨u,hu⟩ := b _ fr ⟨i,hi.resolve_left (hs i)⟩
    refine ⟨u,⟨hu.valid,fun i => by simp [hu.mem,hs],?_,hu.sub⟩,?_⟩
    · exact fun i hi => hu.color i (hi.resolve_left (hs i))
    · exact fun i j hi hj => hu.complete i j (hi.resolve_left (hs i)) (hj.resolve_left (hs j))

theorem Can.merge (a : Can W s c) (b : Can W t d) (disj : ∀ x, s x → t x → False)
    (l : V → Label) (fl : Factors s c l) (fr : Factors t d l)
    (comp : Compatible W s t l) {out : V → U} (post : Factors (fun x => s x ∨ t x) l out) :
    Can W (fun x => s x ∨ t x) out := by
  intro m hm ne
  obtain ⟨f,hf⟩ := factor (l := l) (m := m) (s := fun x => s x ∨ t x)
    (fun x y hx hy eq => hm x y hx hy (post _ _ hx hy eq))
  obtain ⟨p,r,idemp,hp⟩ := reserve f
  obtain ⟨e,he⟩ := a.combine b disj (l := fun x => p (l x))
    (fun x y hx hy eq => congrArg p (fl _ _ hx hy eq))
    (fun x y hx hy eq => congrArg p (fr _ _ hx hy eq))
    (fun x y hx hy he u v hu hv eq eq' =>
      comp _ _ hx hy he _ _ hu hv (p.injective eq) (p.injective eq')) ne
  obtain ⟨u,hu⟩ := he.release r idemp
  exact ⟨u,hu.change (fun x hx => (hp _).trans (hf x hx))⟩

theorem Can.congr {c' : V → U} (a : Can W s c) (hs : ∀ x, s x ↔ t x)
    (hc : Factors s c c') : Can W t c' := by
  have eq : t = s := funext fun x => propext (hs x).symm
  subst t
  exact fun l hl => a l fun x y hx hy he => hl x y hx hy (hc _ _ hx hy he)

theorem Can.empty (h : ∀ x, ¬s x) : Can W s c := by
  rintro _ _ ⟨i,hi⟩
  exact (h _ hi).elim

theorem Can.singleton (v : V) : Can W (fun x => x = v) c := by
  rintro l _ ⟨i,rfl⟩
  refine ⟨.leaf i (l (W.name i)),⟨⟨by simp [leafIds],rfl⟩,?_,?_,?_⟩,?_⟩
  · intro j
    simp [verts,W.inj.eq_iff]
  · intro j he
    obtain rfl := W.inj he
    simp [cls]
  · simp [graph]
  · intro j k hj hk he
    exact (W.irrefl _ (by rwa [hj,hk] at he)).elim

theorem Can.distinct (l : V → Label) (xs : List V)
    (sub : ∀ x, s x → x ∈ xs) (inj : ∀ x y, s x → s y → l x = l y → x = y) :
    Can W s (id : V → V) := by
  induction xs generalizing s with
  | nil => exact Can.empty (fun x h => by simpa using sub x h)
  | cons x xs ih =>
    by_cases h : s x
    · let u (v : V) := s v ∧ v ≠ x
      have a : Can W u id := ih (fun v hv => (List.mem_cons.mp (sub v hv.1)).resolve_left hv.2)
        (fun v w hv hw => inj v w hv.1 hw.1)
      have eq (v) : (u v ∨ v = x) ↔ s v := by unfold u; grind
      have b : Can W (fun v => v = x) id := Can.singleton x
      have fl : Factors u id l := fun _ _ _ _ e => congrArg l e
      have fr : Factors (fun v => v = x) id l := fun _ _ _ _ e => congrArg l e
      have post : Factors (fun v => u v ∨ v = x) l id :=
        fun v w hv hw => inj v w ((eq v).mp hv) ((eq w).mp hw)
      refine (a.merge b (fun _ hv => hv.2) l fl fr ?_ post).congr eq (fun _ _ _ _ e => e)
      intro v w hv hw he i j hi hj ei ej
      have := inj i v ((eq i).mp hi) hv.1 ei
      have := inj j w ((eq j).mp hj) (hw.symm ▸ h) ej
      subst i j
      exact he
    · exact ih (fun v hv => (List.mem_cons.mp (sub v hv)).resolve_left (by rintro rfl; contradiction)) inj

theorem Can.small (xs : List V) (size : xs.length ≤ 17) (sub : ∀ x, s x → x ∈ xs) :
    Can W s c := by
  classical
  let l (x : V) : Label := if h : x ∈ xs then
    ⟨xs.idxOf x, (List.idxOf_lt_length_iff.mpr h).trans_le size⟩ else 0
  have inj (x y) (hx : s x) (hy : s y) (eq : l x = l y) : x = y := by
    simp only [l,dif_pos (sub x hx),dif_pos (sub y hy),Fin.mk.injEq] at eq
    exact (List.idxOf_inj (sub x hx)).mp eq
  exact (Can.distinct (W := W) l xs sub inj).congr (fun _ => Iff.rfl)
    (fun _ _ _ _ e => congrArg c e)

/-- Add one independently built batch. The join relation runs from a new
color to an old color. Each join must also be safe inside each operand and
in the reverse direction, since both operands can use the same labels. -/
theorem Can.attach (a : Can W s c) (small : Can W t d)
    (disj : ∀ x, s x → t x → False) {b : V → T} (init : Factors t d b)
    (code : T → Label) (inj : Function.Injective code)
    (R : T → T → Prop)
    (cross : ∀ x y, t x → s y → (W.edge x y ↔ R (b x) (c y)))
    (oo : ∀ x y, s x → s y → R (c x) (c y) → W.edge x y)
    (nn : ∀ x y, t x → t y → R (b x) (b y) → W.edge x y)
    (on' : ∀ x y, s x → t y → R (c x) (b y) → W.edge x y)
    (release : T → U) {s' : V → Prop} {out : V → U}
    (mem : ∀ x, s' x ↔ s x ∨ t x)
    (old : ∀ x, s x → out x = release (c x)) (new : ∀ x, t x → out x = release (b x)) :
    Can W s' out := by
  classical
  let col x := if t x then b x else c x
  have oc (x) (hx : s x) : col x = c x := if_neg (disj x hx)
  have nc (x) (hx : t x) : col x = b x := if_pos hx
  have safe (x y) (hx : s x ∨ t x) (hy : s y ∨ t y) : R (col x) (col y) → W.edge x y := by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [oc x hx,oc y hy]; exact oo x y hx hy
    · rw [oc x hx,nc y hy]; exact on' x y hx hy
    · rw [nc x hx,oc y hy]; exact (cross x y hx hy).mpr
    · rw [nc x hx,nc y hy]; exact nn x y hx hy
  have oc' (x) (hx : s x ∨ t x) : out x = release (col x) := by
    rcases hx with hx|hx
    · rw [oc x hx,old x hx]
    · rw [nc x hx,new x hx]
  have result : Can W (fun x => s x ∨ t x) out := by
    apply a.merge small disj (fun x => code (col x))
    · intro x y hx hy eq
      simp only [oc x hx,oc y hy,eq]
    · intro x y hx hy eq
      simp only [nc x hx,nc y hy,init x y hx hy eq]
    · intro x y hx hy he i j hi hj ei ej
      apply W.symm
      apply safe j i hj hi
      rw [inj ej,inj ei,oc x hx,nc y hy]
      exact (cross y x hy hx).mp (W.symm he)
    · intro x y hx hy eq
      rw [oc' _ hx,oc' _ hy,inj eq]
  exact result.congr (fun x => (mem x).symm) (fun _ _ _ _ e => e)

end Lax334601Proofs.Build
