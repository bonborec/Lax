import Lax715214Proofs.Balance

namespace Lax715214Proofs
open Finset Classical
noncomputable section

/-- Labels are arbitrary incidences, unrelated to graph edges. -/
def labels (L : Edges) (T : Vertices) : Vertices :=
  (L.filter (fun p => p.1 ∈ T)).image Prod.snd

theorem mem_labels {L : Edges} {T : Vertices} {x : ℕ} :
    x ∈ labels L T ↔ ∃ v ∈ T, (v,x) ∈ L := by
  simp [labels,and_comm]

theorem labels_mono (L : Edges) {T U : Vertices} (le : T ⊆ U) : labels L T ⊆ labels L U := by
  intro x h
  obtain ⟨v,hv,m⟩ := mem_labels.mp h
  exact mem_labels.mpr ⟨v,le hv,m⟩

theorem labels_union (L : Edges) (T U : Vertices) :
    labels L (T ∪ U) = labels L T ∪ labels L U := by
  ext
  simp only [mem_union,mem_labels]
  grind

abbrev Table (ι : Type) := Finset (ι × Vertices)

def tab {ι : Type} [DecidableEq ι] (D : Finset ι) (f : ι → Vertices) : Table ι :=
  D.image (fun i => (i,f i))

def cell {ι : Type} [DecidableEq ι] (t : Table ι) (a : ι) :=
  (t.filter (fun p => p.1 = a)).biUnion Prod.snd

@[simp] theorem cell_tab {ι : Type} [DecidableEq ι] {D : Finset ι} (f : ι → Vertices)
    {a : ι} (h : a ∈ D) : cell (tab D f) a = f a := by
  ext x
  simp [cell,tab,h]

/-- A frame describes a partition at a cut. A slot is named by the
nonempty set of anchors in its block. The extra empty key denotes
an absent portion when we combine siblings. -/
structure Frame where
  keys : Family
  core : Table Vertices
  outer : Table Vertices
  paint : Table Vertices
  rect : Table (Vertices × Vertices)
  money : Table Vertices
  dust : Vertices
  away : Vertices

namespace Frame

abbrev Raw := (Family × Table Vertices × Table Vertices × Table Vertices) ×
    Table (Vertices × Vertices) × Table Vertices × Vertices × Vertices

def raw (f : Frame) : Raw :=
  ((f.keys,f.core,f.outer,f.paint),f.rect,f.money,f.dust,f.away)

def ofRaw (t : Raw) : Frame :=
  ⟨t.1.1,t.1.2.1,t.1.2.2.1,t.1.2.2.2,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2⟩

theorem raw_inj : Function.Injective raw := Function.LeftInverse.injective
  (show Function.LeftInverse ofRaw raw from fun _ => rfl)

instance : Pack Frame := ⟨fun f => enc f.raw⟩

theorem read {I : Type} {C : Context I} {f : I → Frame} (h : Can C f) :
    Can C (fun i => (f i).raw) := h.view fun _ => rfl

instance : Ranked Frame := by
  let := Ranked.ord (α := Raw)
  refine ⟨LinearOrder.lift' raw raw_inj,?_⟩
  intro I C f g u v
  exact (read u).rankLt (read v)

def addr (f : Frame) := insert (∅ : Vertices) f.keys
def inside (f : Frame) (K : Vertices) := cell f.core K
def outside (f : Frame) (K : Vertices) := cell f.outer K
def tags (f : Frame) (K : Vertices) := cell f.paint K
def matrix (f : Frame) (K D : Vertices) := cell f.rect (K,D)
def room (f : Frame) (K : Vertices) := (cell f.money K).card

end Frame

/-- Information supplied by the inside of a cut. -/
structure Inside (E L : Edges) (V X A : Vertices) (P : Family) (f : Frame) : Prop where
  keys : f.keys = restrict P A
  core : ∀ K ∈ f.addr, f.inside K = mask E X (V \ X) (piece P K)
  paint : ∀ K ∈ f.addr, f.tags K = labels L (piece P K)
  rect : ∀ K ∈ f.addr, ∀ D ∈ f.addr, f.matrix K D = color E (piece P K) (piece P D)
  dust : f.dust = mask E X (V \ X) (flat (far P A))

/-- The expected exterior. Each named part may have an outside
attachment. Only the union of supports is recorded for the rest. -/
structure Outside (E : Edges) (V X : Vertices) (Q : Family) (f : Frame) : Prop where
  outer : ∀ K ∈ f.addr, f.outside K = mask E (V \ X) X (piece Q K \ X)
  away : f.away = mask E (V \ X) X (flat (far Q X))

/-- The local obligations evaluated in any matching global partition. -/
structure Bound (E : Edges) (X A : Vertices) (Q : Family) (f : Frame) : Prop where
  uniform : ∀ T ∈ hidden Q X A, ∀ z ∈ flat (far Q X), ¬ Red E T {z}
  degree : ∀ T ∈ hidden Q X A, (redSet E (near Q X) T).card ≤ 2
  room : ∀ T ∈ near Q A, (redSet E (hidden Q X A) T).card ≤ f.room (T ∩ A)

/-- A frame's concrete witness is a partition of the inside only.
There is no requirement that the guessed exterior is realizable. -/
structure Real (E L : Edges) (V X A : Vertices) (P : Family) (f : Frame) : Prop where
  parts : Parts X P
  inside : Inside E L V X A P f
  sound : ∀ Q, Parts V Q → restrict Q X = P → Marked Q X A →
    Outside E V X Q f → Bound E X A Q f

/-- A frame read off a global partition, with specified credits. -/
def record (E L : Edges) (V X A : Vertices) (Q : Family) (c : Vertices → ℕ) : Frame :=
  let keys := restrict Q A
  let D := insert ∅ keys
  let inner := fun K => piece Q K ∩ X
  ⟨keys,tab D (fun K => mask E X (V \ X) (inner K)),
    tab D (fun K => mask E (V \ X) X (piece Q K \ X)),tab D (fun K => labels L (inner K)),
    tab (D ×ˢ D) (fun p => color E (inner p.1) (inner p.2)),
    tab D (fun K => range (c K)),mask E X (V \ X) (flat (hidden Q X A)),
    mask E (V \ X) X (flat (far Q X))⟩

variable {E L : Edges} {V X Y A B T U K D : Vertices} {P Q : Family} {f : Frame}

theorem piece_project (p : Parts V Q) (xv : X ⊆ V) (ax : A ⊆ X)
    (k : K ∈ insert (∅ : Vertices) (restrict Q A)) :
    piece (restrict Q X) K = piece Q K ∩ X := by
  rcases mem_insert.mp k with rfl|k
  · simp
  obtain ⟨T,t,rfl⟩ := key_near k
  have a := (p.project xv).piece_key (key_project ax t)
  rw [key_inter _ ax] at a
  rw [p.piece_key t,a]

theorem record_inside (E L : Edges) (p : Parts V Q) (xv : X ⊆ V) (m : Marked Q X A)
    (c : Vertices → ℕ) : Inside E L V X A (restrict Q X) (record E L V X A Q c) := by
  refine ⟨(restrict_restrict _ m.sub).symm,?_,?_,?_,?_⟩
  · intro K k
    rw [piece_project p xv m.sub k]
    exact cell_tab _ k
  · intro K k
    rw [piece_project p xv m.sub k]
    exact cell_tab _ k
  · intro K k D d
    rw [piece_project p xv m.sub k,piece_project p xv m.sub d]
    exact cell_tab _ (mem_product.mpr ⟨k,d⟩)
  · rw [← m.hidden_eq];rfl

theorem record_outside (E L : Edges) (V X A : Vertices) (Q : Family) (c : Vertices → ℕ) :
    Outside E V X Q (record E L V X A Q c) :=
  ⟨fun _ h => cell_tab _ h,rfl⟩

theorem record_room (E L : Edges) (V X : Vertices) (c : Vertices → ℕ)
    (k : K ∈ insert (∅ : Vertices) (restrict Q A)) :
    (record E L V X A Q c).room K = c K := by
  simp only [Frame.room,record,cell_tab _ k,card_range]

end
end Lax715214Proofs
