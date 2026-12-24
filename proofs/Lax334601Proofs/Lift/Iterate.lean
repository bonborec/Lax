import Lax334601Proofs.Lift.LiftLower
import Lax334601Proofs.Lift.SimpleLiftUpper

/-!
Iterated simple lifts, and graphs given by a list of names with an adjacency relation.
A list enumerates a graph when it has no duplicates and its entries are the images of the
vertices under an injective naming that carries the adjacency. Lifting the list and the
relation then enumerates the lifted graph.
-/

namespace Lax334601Proofs.CliqueWidth

set_option autoImplicit false

open SimpleLiftVertex

variable {X V : Type}

/-! ## Graphs on list positions -/

/-- The graph on the positions of a list. -/
def listGraph (L : List X) (E : X → X → Prop) (sym : ∀ x y, E x y → E y x)
    (irr : ∀ x, ¬ E x x) : SimpleGraph (Fin L.length) where
  Adj i j := E (L.get i) (L.get j)
  symm := ⟨fun _ _ h => sym _ _ h⟩
  loopless := ⟨fun _ h => irr _ h⟩

/-- `L` lists the vertices of `G` under an injective naming `f` that carries adjacency to `E`. -/
structure Enum (L : List X) (E : X → X → Prop) (G : SimpleGraph V) where
  f : V → X
  inj : Function.Injective f
  mem : ∀ x, x ∈ L ↔ ∃ v, f v = x
  nodup : L.Nodup
  adj : ∀ v w, G.Adj v w ↔ E (f v) (f w)

namespace Enum

variable {L : List X} {E : X → X → Prop} {G : SimpleGraph V}

theorem exists_pos (h : Enum L E G) (i : Fin L.length) : ∃ v, h.f v = L.get i :=
  (h.mem _).mp (List.get_mem L i)

/-- The vertex at a position. -/
noncomputable def at_ (h : Enum L E G) (i : Fin L.length) : V := (h.exists_pos i).choose

theorem f_at (h : Enum L E G) (i : Fin L.length) : h.f (h.at_ i) = L.get i :=
  (h.exists_pos i).choose_spec

theorem bij (h : Enum L E G) : Function.Bijective h.at_ := by
  constructor
  · intro i j e
    have : L.get i = L.get j := by rw [← h.f_at, ← h.f_at, e]
    exact (List.Nodup.get_inj_iff h.nodup).mp this
  · intro v
    obtain ⟨i, hi⟩ := List.get_of_mem ((h.mem (h.f v)).mpr ⟨v, rfl⟩)
    exact ⟨i, h.inj ((h.f_at i).trans hi)⟩

/-- The list graph is isomorphic to the enumerated graph. -/
noncomputable def iso (h : Enum L E G) (sym : ∀ x y, E x y → E y x) (irr : ∀ x, ¬ E x x) :
    listGraph L E sym irr ≃g G where
  toEquiv := Equiv.ofBijective h.at_ h.bij
  map_rel_iff' := by
    intro i j
    change G.Adj (h.at_ i) (h.at_ j) ↔ E (L.get i) (L.get j)
    rw [h.adj, h.f_at, h.f_at]

end Enum

/-! ## One lift -/

def liftMap (f : V → X) : SimpleLiftVertex V → SimpleLiftVertex X
  | .apex => .apex
  | .core c v => .core c (f v)
  | .guard c v => .guard c (f v)

def liftList (L : List X) : List (SimpleLiftVertex X) :=
  .apex :: (L.map (.core 0) ++ (L.map (.guard 0) ++ (L.map (.core 1) ++ L.map (.guard 1))))

def liftRel (E : X → X → Prop) : SimpleLiftVertex X → SimpleLiftVertex X → Prop
  | .core c v, .core d w => c = d ∧ E v w
  | .core c v, .guard d w => c = d ∧ v = w
  | .guard c v, .core d w => c = d ∧ v = w
  | .apex, .core _ _ => True
  | .core _ _, .apex => True
  | _, _ => False

theorem liftRel_symm {E : X → X → Prop} (sym : ∀ x y, E x y → E y x) :
    ∀ x y, liftRel E x y → liftRel E y x := by
  rintro (_ | ⟨c, v⟩ | ⟨c, v⟩) (_ | ⟨d, w⟩ | ⟨d, w⟩) h <;>
    simp only [liftRel] at h ⊢ <;> first | trivial | exact ⟨h.1.symm, sym _ _ h.2⟩ |
      exact ⟨h.1.symm, h.2.symm⟩

theorem liftRel_irrefl {E : X → X → Prop} (irr : ∀ x, ¬ E x x) :
    ∀ x, ¬ liftRel E x x := by
  rintro (_ | ⟨c, v⟩ | ⟨c, v⟩) h <;> simp only [liftRel] at h
  exact irr v h.2

def Enum.lift {L : List X} {E : X → X → Prop} {G : SimpleGraph V} (h : Enum L E G) :
    Enum (liftList L) (liftRel E) (simpleLift G) where
  f := liftMap h.f
  inj := by
    rintro (_ | ⟨c, v⟩ | ⟨c, v⟩) (_ | ⟨d, w⟩ | ⟨d, w⟩) e <;>
      simp only [liftMap, reduceCtorEq, core.injEq, guard.injEq] at e ⊢
    · exact ⟨e.1, h.inj e.2⟩
    · exact ⟨e.1, h.inj e.2⟩
  mem := by
    have hc (c : Fin 2) (y : X) : y ∈ L ↔ ∃ v, h.f v = y := h.mem y
    rintro (_ | ⟨c, y⟩ | ⟨c, y⟩)
    · exact ⟨fun _ => ⟨.apex, rfl⟩, fun _ => List.mem_cons_self⟩
    all_goals
      simp only [liftList, List.mem_cons, reduceCtorEq, false_or, List.mem_append, List.mem_map,
        core.injEq, guard.injEq]
      constructor
      · rintro (⟨y', hy, e⟩ | ⟨y', hy, e⟩ | ⟨y', hy, e⟩ | ⟨y', hy, e⟩) <;>
          first
            | (obtain ⟨rfl, rfl⟩ := e
               obtain ⟨v, rfl⟩ := (h.mem y').mp hy
               first | exact ⟨.core _ v, rfl⟩ | exact ⟨.guard _ v, rfl⟩)
            | cases e
      · rintro ⟨_ | ⟨d, v⟩ | ⟨d, v⟩, e⟩ <;> simp only [liftMap, reduceCtorEq, core.injEq,
          guard.injEq] at e
        all_goals
          obtain ⟨rfl, rfl⟩ := e
          have hm : h.f v ∈ L := (h.mem _).mpr ⟨v, rfl⟩
          fin_cases d <;> simp [hm]
  nodup := by
    let tg : SimpleLiftVertex X → ℕ
      | .apex => 0
      | .core c _ => 2 * c.val + 1
      | .guard c _ => 2 * c.val + 2
    have hm (g : X → SimpleLiftVertex X) (n : ℕ) (hg : ∀ x, tg (g x) = n) :
        ∀ y ∈ L.map g, tg y = n := by
      intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      exact hg x
    have dis (M M' : List (SimpleLiftVertex X)) (n : ℕ) (hM : ∀ y ∈ M, tg y = n)
        (hM' : ∀ y ∈ M', tg y ≠ n) : ∀ a ∈ M, ∀ b ∈ M', a ≠ b :=
      fun a ha b hb e => hM' b hb (e ▸ hM a ha)
    have m (g : X → SimpleLiftVertex X) (hg : Function.Injective g) : (L.map g).Nodup :=
      h.nodup.map hg
    have h1 := hm (.core 0) 1 (fun _ => rfl)
    have h2 := hm (.guard 0) 2 (fun _ => rfl)
    have h3 := hm (.core 1) 3 (fun _ => rfl)
    have h4 := hm (.guard 1) 4 (fun _ => rfl)
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨m _ (fun _ _ e => by injection e),
      List.nodup_append.mpr ⟨m _ (fun _ _ e => by injection e),
        List.nodup_append.mpr ⟨m _ (fun _ _ e => by injection e),
          m _ (fun _ _ e => by injection e), dis _ _ 3 h3 ?_⟩, dis _ _ 2 h2 ?_⟩,
      dis _ _ 1 h1 ?_⟩⟩
    · intro hm'
      simp only [List.mem_append] at hm'
      rcases hm' with e | e | e | e
      · exact absurd (h1 _ e) (fun h => by simp [tg] at h)
      · exact absurd (h2 _ e) (fun h => by simp [tg] at h)
      · exact absurd (h3 _ e) (fun h => by simp [tg] at h)
      · exact absurd (h4 _ e) (fun h => by simp [tg] at h)
    · intro y hy; rw [h4 y hy]; decide
    · intro y hy
      rcases List.mem_append.mp hy with e | e
      · rw [h3 y e]; decide
      · rw [h4 y e]; decide
    · intro y hy
      rcases List.mem_append.mp hy with e | e
      · rw [h2 y e]; decide
      rcases List.mem_append.mp e with e | e
      · rw [h3 y e]; decide
      · rw [h4 y e]; decide
  adj := by
    rintro (_ | ⟨c, v⟩ | ⟨c, v⟩) (_ | ⟨d, w⟩ | ⟨d, w⟩) <;>
      simp only [simpleLift, liftMap, liftRel]
    · rw [h.adj]
    · exact ⟨fun ⟨a, b⟩ => ⟨a, b ▸ rfl⟩, fun ⟨a, b⟩ => ⟨a, h.inj b⟩⟩
    · exact ⟨fun ⟨a, b⟩ => ⟨a, b ▸ rfl⟩, fun ⟨a, b⟩ => ⟨a, h.inj b⟩⟩

/-! ## Iteration -/

/-- The vertices of the `d`-fold simple lift. -/
def LV : ℕ → Type → Type
  | 0, X => X
  | d + 1, X => SimpleLiftVertex (LV d X)

def liftG : (d : ℕ) → SimpleGraph V → SimpleGraph (LV d V)
  | 0, G => G
  | d + 1, G => simpleLift (liftG d G)

def liftNames : (d : ℕ) → List X → List (LV d X)
  | 0, L => L
  | d + 1, L => liftList (liftNames d L)

def liftRels : (d : ℕ) → (X → X → Prop) → LV d X → LV d X → Prop
  | 0, E => E
  | d + 1, E => liftRel (liftRels d E)

theorem liftRels_symm {E : X → X → Prop} (sym : ∀ x y, E x y → E y x) :
    ∀ d, ∀ x y, liftRels d E x y → liftRels d E y x
  | 0 => sym
  | d + 1 => liftRel_symm (liftRels_symm sym d)

theorem liftRels_irrefl {E : X → X → Prop} (irr : ∀ x, ¬ E x x) :
    ∀ d, ∀ x, ¬ liftRels d E x x
  | 0 => irr
  | d + 1 => liftRel_irrefl (liftRels_irrefl irr d)

def Enum.iter {L : List X} {E : X → X → Prop} {G : SimpleGraph V} (h : Enum L E G) :
    (d : ℕ) → Enum (liftNames d L) (liftRels d E) (liftG d G)
  | 0 => h
  | d + 1 => (h.iter d).lift

theorem cwle_liftG {K : ℕ} (hK : 2 ≤ K) (G : SimpleGraph V) :
    ∀ d, CWLe (K + d) (liftG d G) ↔ CWLe K G
  | 0 => Iff.rfl
  | d + 1 => by
      rw [← cwle_liftG hK G d]
      have up := simpleLift_upper (K := K + (d + 1)) (by omega) (liftG d G)
      have down := simpleLift_lower (k := K + (d + 1)) (liftG d G)
      rw [show K + (d + 1) - 1 = K + d by omega] at up down
      exact ⟨down, up⟩

end Lax334601Proofs.CliqueWidth
