import Lax334601Proofs.CW7.Tasks

/-! Concrete units and items. All arm indices have dependent finite types,
so there are no unused vertices in these graphs. -/

namespace Lax334601Proofs.CW7
set_option autoImplicit false

inductive Shade where
  | red | blue | center
  deriving DecidableEq

namespace Shade

def col : Shade → Option Bool
  | .red => some false
  | .blue => some true
  | .center => none

def touch : Rel Shade
  | .red,.blue | .blue,.red | .blue,.center | .center,.blue => True
  | _,_ => False

theorem to_center (s : Shade → Bool) (h : ∀ a b, touch a b → s a = s b)
    (a) : s a = s center := by
  cases a
  · exact (h red blue trivial).trans (h blue center trivial)
  · exact h blue center trivial
  · rfl

theorem centers (a b) (h : col a = none) (g : col b = none) : ¬ touch a b := by
  cases a <;> cases b <;> simp_all [col,touch]

end Shade

variable {I : Type}

def units (I : Type) : Tasks I where
  J := { V := I × Shade
         col := fun x => x.2.col
         edge := fun x y => x.1 = y.1 ∧ x.2.touch y.2 }
  owner := Prod.fst
  base i := (i,.center)
  named _ := rfl
  center _ := rfl
  colors := by
    rintro i (_|_)
    · exact ⟨(i,.red),rfl,rfl⟩
    · exact ⟨(i,.blue),rfl,rfl⟩
  inner _ _ h := h.1
  apart _ _ h g e := Shade.centers _ _ h g e.2
  connected := by
    rintro i s h ⟨j,x⟩ e
    change j = i at e
    subst j
    exact Shade.to_center (fun a => s (i,a)) (fun a b t => h (i,a) (i,b) rfl rfl ⟨rfl,t⟩) x

inductive Item (n : I → ℕ) where
  | arm (i : I) (p : Fin (n i)) (c : Shade)
  | hub (i : I)

namespace Item

variable {n : I → ℕ}

def owner : Item n → I
  | .arm i _ _ | .hub i => i

def col : Item n → Option Bool
  | .arm _ _ c => c.col
  | .hub _ => some false

def edge : Rel (Item n)
  | .arm i p c, .arm j q d => i = j ∧ p.val = q.val ∧ c.touch d
  | .hub i, .arm j _ d | .arm j _ d, .hub i => i = j ∧ d = .center
  | .hub _, .hub _ => False

theorem inner (x y : Item n) (e : edge x y) : owner x = owner y := by
  cases x <;> cases y <;> simp_all [owner,edge]

theorem apart (x y : Item n) (hx : col x = none) (hy : col y = none) : ¬ edge x y := by
  cases x <;> cases y <;> simp [col] at hx hy
  exact fun h => Shade.centers _ _ hx hy h.2.2

theorem connected (i : I) (s : Item n → Bool)
    (h : ∀ v w, owner v = i → owner w = i → edge v w → s v = s w)
    (v) (hv : owner v = i) : s v = s (.hub i) := by
  cases v with
  | hub j =>
    change j = i at hv
    subst j; rfl
  | arm j p c =>
    change j = i at hv
    subst j
    have e := Shade.to_center (fun a => s (.arm i p a))
      (fun a b t => h _ _ rfl rfl ⟨rfl,rfl,t⟩) c
    exact e.trans (h _ _ rfl rfl ⟨rfl,rfl⟩)

def tasks (n : I → ℕ) (pos : ∀ i, 0 < n i) : Tasks I where
  J := ⟨Item n,col,edge⟩
  owner := owner
  base i := .arm i ⟨0,pos i⟩ .center
  named _ := rfl
  center _ := rfl
  colors := by
    rintro i (_|_)
    · exact ⟨.arm i ⟨0,pos i⟩ .red,rfl,rfl⟩
    · exact ⟨.arm i ⟨0,pos i⟩ .blue,rfl,rfl⟩
  inner := inner
  apart := apart
  connected i s h v hv :=
    (connected i s h v hv).trans (connected i s h (.arm i ⟨0,pos i⟩ .center) rfl).symm

variable (pos : ∀ i, 0 < n i) {t : Shape} {U : Finset I}

def arms {A : Board} (pos : ∀ i, 0 < n i) (i : I) :
    Vertex A (units (Fin (n i))).J → Vertex A (tasks n pos).J
  | .body v => .body v
  | .wall w => .wall w
  | .job (p,c) => .job (.arm i p c : Item n)

theorem arms_inj {A : Board} (i) : Function.Injective (arms (A := A) pos i) := by
  rintro (v|w|⟨p,c⟩) (v'|w'|⟨p',c'⟩) h <;> unfold arms at h <;> cases h <;> rfl

theorem arms_adj {A : Board} (i) (x y : Vertex A (units (Fin (n i))).J) :
    Vertex.adj x y ↔ Vertex.adj (arms pos i x) (arms pos i y) := by
  rcases x with (v|w|⟨p,c⟩) <;> rcases y with (v'|w'|⟨q,d⟩) <;> try rfl
  change (p = q ∧ c.touch d) ↔ (i = i ∧ p.val = q.val ∧ c.touch d)
  simp [Fin.ext_iff]

theorem arms_out {A : Board} (i) (x : Vertex A (units (Fin (n i))).J) :
    Vertex.output (arms pos i x) = Vertex.output x := by
  rcases x with (v|w|⟨p,c⟩) <;> rfl

theorem bound (i) (hi : i ∈ U) (h : (tasks n pos).feasible t U) : n i ≤ t.cap := by
  have g : (units (Fin (n i))).feasible t Finset.univ := by
    apply Good.pull h (arms_inj pos i) _ (fun x y _ _ => arms_adj pos i x y)
    · intro x y _ _ eq
      exact (arms_out pos i x).symm.trans (eq.trans (arms_out pos i y))
    · rintro (_|_|⟨p,c⟩) _ <;> trivial
  simpa using (units (Fin (n i))).capacity g

end Item
end Lax334601Proofs.CW7
