import Lax334601Proofs.CW7.Partition

/-!
The recursive background and the job interface. A Boolean hue is red
(false) or blue (true). The auxiliary body vertices have outputs D, E.
The clock of a background is a clique.
-/

namespace Lax334601Proofs.CW7
set_option autoImplicit false

def PartialN {V W : Type} (n : V → W → Prop) (x : V) : Prop :=
  (∃ w, n x w) ∧ ∃ w, ¬ n x w

/-- Abstract hypotheses on a child. The last field expresses that each
component of the body contains a vertex with a proper nonempty clock row. -/
structure Board where
  B : Type
  W : Type
  w : W
  hue : B → Bool
  aux : B → Bool
  edge : Rel B
  sees : B → W → Prop
  clean : ∀ x, aux x = true → ∀ u, sees x u
  spare : ∀ b, ∃ x, hue x = b ∧ aux x = true
  solid : ∀ b, ∃ x, hue x = b ∧ aux x = false ∧ ∀ u, sees x u
  mixed : ∀ b, ∃ x, hue x = b ∧ PartialN sees x
  anchor : ∀ s : B → Bool, (∀ x y, edge x y → s x = s y) →
    ∀ x, ∃ y, s y = s x ∧ PartialN sees y

/-- Connected jobs can be treated together by taking a subset of active
vertices that is a union of components. The colour none is C. -/
structure Jobs where
  V : Type
  col : V → Option Bool
  edge : Rel V

structure Several (J : Jobs) (S : J.V → Prop) : Prop where
  hasC : ∃ v, S v ∧ J.col v = none
  other : ∀ v, S v → ∃ w, S w ∧ J.col w = none ∧ ¬ J.edge v w ∧ ¬ J.edge w v
  apart : ∀ v w, S v → S w → J.col v = none → J.col w = none → ¬ J.edge v w
  meet : ∀ s : J.V → Bool, (∀ v w, S v → S w → J.edge v w → s v = s w) →
    ∀ v, S v → ∀ b, ∃ w, S w ∧ s w = s v ∧ J.col w = some b

inductive Vertex (A : Board) (J : Jobs) where
  | body (x : A.B)
  | wall (w : A.W)
  | job (v : J.V)

namespace Vertex
variable {A : Board} {J : Jobs}

def adj : Rel (Vertex A J)
  | .body x, .body y => A.edge x y
  | .body x, .wall w | .wall w, .body x => A.sees x w
  | .wall u, .wall w => u ≠ w
  | .job v, .wall _ | .wall _, .job v => J.col v ≠ none
  | .job v, .job w => J.edge v w
  | _, _ => False

def keep (S : J.V → Prop) : Vertex A J → Prop
  | .job v => S v
  | _ => True

def paint (b : Bool) : Color := if b then 1 else 0
def auxPaint (b : Bool) : Color := if b then 3 else 2

def output : Vertex A J → Color
  | .body x => if A.aux x then auxPaint (A.hue x) else paint (A.hue x)
  | .wall _ => 4
  | .job v => (J.col v).elim 5 paint

end Vertex

def Feasible (A : Board) (J : Jobs) (S : J.V → Prop) : Prop :=
  Good (Vertex.adj (A := A) (J := J)) (Vertex.keep S) Vertex.output

namespace Branch
variable (a : Bool → Board)

/-- The body of a parent. -/
inductive Body where
  | old (i : Bool) (x : (a i).B)
  | x (i : Bool)
  | d (i : Bool)
  | z
  | e

abbrev Wall := (i : Bool) × (a i).W

variable {a}

def hue : Body a → Bool
  | .old i x => (a i).hue x
  | .x _ | .d _ => false
  | .z | .e => true

def aux : Body a → Bool
  | .d _ | .e => true
  | _ => false

def edge : Rel (Body a)
  | .old i x, .old j y => ∃ h : i = j, (a j).edge (h ▸ x) y
  | .x i, .x j => i ≠ j
  | .x i, .d j | .d j, .x i => i = j
  | .z, .e | .e, .z => True
  | _, _ => False

def sees : Body a → Wall a → Prop
  | .old i x, ⟨j,w⟩ => if h : i = j then (a j).sees (h ▸ x) w else (a i).aux x = false
  | .x i, ⟨j,_⟩ => i ≠ j
  | .z, ⟨j,_⟩ => j = false
  | .d _, _ | .e, _ => True

@[simp] theorem edge_self (i) (x y : (a i).B) :
    edge (a := a) (.old i x) (.old i y) ↔ (a i).edge x y := by simp [edge]

@[simp] theorem sees_self (i) (x : (a i).B) (w : (a i).W) :
    sees (a := a) (.old i x) ⟨i,w⟩ ↔ (a i).sees x w := by simp [sees]

@[simp] theorem sees_other (i) (x : (a i).B) (w : (a (!i)).W) :
    sees (a := a) (.old i x) ⟨!i,w⟩ ↔ (a i).aux x = false := by simp [sees]

@[simp] theorem other_sees (i) (x : (a (!i)).B) (w : (a i).W) :
    sees (a := a) (.old (!i) x) ⟨i,w⟩ ↔ (a (!i)).aux x = false := by simp [sees]

theorem old_mixed (i) (x : (a i).B) (h : PartialN (a i).sees x) :
    PartialN (sees (a := a)) (.old i x) := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h
  exact ⟨⟨⟨i,u⟩,(sees_self _ _ _).mpr hu⟩,⟨⟨i,v⟩,fun e => hv ((sees_self _ _ _).mp e)⟩⟩

theorem x_mixed (i) : PartialN (sees (a := a)) (.x i) :=
  ⟨⟨⟨!i,(a (!i)).w⟩,by simp [sees]⟩,⟨⟨i,(a i).w⟩,by simp [sees]⟩⟩

theorem z_mixed : PartialN (sees (a := a)) .z :=
  ⟨⟨⟨false,(a false).w⟩,rfl⟩,⟨⟨true,(a true).w⟩,by simp [sees]⟩⟩

theorem old_solid (i) (x : (a i).B) (hx : (a i).aux x = false)
    (hu : ∀ w, (a i).sees x w) (w : Wall a) : sees (.old i x) w := by
  obtain ⟨j,w⟩ := w
  by_cases h : i = j
  · subst j; exact (sees_self _ _ _).mpr (hu _)
  · simp [sees,h,hx]

def board (a : Bool → Board) : Board where
  B := Body a
  W := Wall a
  w := ⟨false,(a false).w⟩
  hue := hue
  aux := aux
  edge := edge
  sees := sees
  clean := by
    rintro (_|_|_|_|_) h ⟨j,w⟩ <;> simp_all [aux,sees]
  spare := by
    rintro (_|_)
    · exact ⟨.d false,rfl,rfl⟩
    · exact ⟨.e,rfl,rfl⟩
  solid := by
    intro b
    obtain ⟨x,hx,h,u⟩ := (a false).solid b
    exact ⟨.old false x,hx,rfl,old_solid _ _ h u⟩
  mixed := by
    intro b
    obtain ⟨x,hx,h⟩ := (a false).mixed b
    exact ⟨.old false x,hx,old_mixed _ _ h⟩
  anchor := by
    intro s h v
    cases v with
    | old i x =>
      obtain ⟨y,e,k⟩ := (a i).anchor (fun z => s (.old i z))
        (fun _ _ g => h _ _ ((edge_self _ _ _).mpr g)) x
      exact ⟨.old i y,e,old_mixed _ _ k⟩
    | x i => exact ⟨.x i,rfl,x_mixed i⟩
    | d i => exact ⟨.x i,h _ _ rfl,x_mixed i⟩
    | z => exact ⟨.z,rfl,z_mixed⟩
    | e => exact ⟨.z,h _ _ trivial,z_mixed⟩

end Branch
end Lax334601Proofs.CW7
