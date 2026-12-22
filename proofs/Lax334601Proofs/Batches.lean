import Lax334601Proofs.Palette

namespace Lax334601Proofs.Upper
open Lax334601Proofs.Indexing Body Role Vertex Reduction Atom Build Chain
open Scene
open Shade
variable {A : Instance} {o : Order A} {a b : Piece A} {i j k r c : ℕ} {x y : Name}
attribute [local irreducible] Reduction.output

abbrev Marks := Name → Shade → Prop

/-- At the indicated stage, the expression realizes an allowed coloring. -/
def Made (A : Instance) (s : Name → Prop) (M : Marks) :=
  ∃ l : Name → Shade, Can (world A) s l ∧ ∀ x, s x → M x (l x)

variable {s t u : Name → Prop} {M N P' : Marks}

/-- A certificate for adding a batch specifies the safe joins and the colors
to keep. It suffices to classify the old and new vertices by their marks. -/
structure Step (A : Instance) (M N P' : Marks) (R : Shade → Shade → Prop)
    (release : Shade → Shade) : Prop where
  cross : ∀ {x y i j}, N x i → M y j → ((world A).edge x y ↔ R i j)
  oo : ∀ {x y i j}, M x i → M y j → R i j → (world A).edge x y
  nn : ∀ {x y i j}, N x i → N y j → R i j → (world A).edge x y
  on' : ∀ {x y i j}, M x i → N y j → R i j → (world A).edge x y
  old : ∀ {x i}, M x i → P' x (release i)
  new : ∀ {x i}, N x i → P' x (release i)

theorem Made.next (old : Made A s M)
    (small : Can (world A) t (id : Name → Name))
    (mark : ∀ x, t x → ∃ z, N x z)
    (disj : ∀ x, s x → t x → False) (union : ∀ x, u x ↔ s x ∨ t x)
    {R release} (h : Step A M N P' R release) : Made A u P' := by
  classical
  obtain ⟨l,hl,ml⟩ := old
  let b (x) := if hx : t x then (mark x hx).choose else base b1
  have mb (x) (hx : t x) : N x (b x) := by
    simp only [b,dif_pos hx]
    exact (mark x hx).choose_spec
  let out x := if t x then release (b x) else release (l x)
  refine ⟨out,hl.attach (b := b) small disj (fun _ _ _ _ e => congrArg b e) code code_inj R
    (fun x y hx hy => h.cross (mb x hx) (ml y hy))
    (fun x y hx hy => h.oo (ml x hx) (ml y hy))
    (fun x y hx hy => h.nn (mb x hx) (mb y hy))
    (fun x y hx hy => h.on' (ml x hx) (mb y hy)) release union
    (fun x hx => if_neg (disj x hx)) (fun x hx => if_pos hx),?_⟩
  intro x hx
  rcases (union x).mp hx with hs|ht
  · simp only [out,if_neg (disj x hs)]
    exact h.old (ml x hs)
  · simp only [out,if_pos ht]
    exact h.new (mb x ht)

def plain (A : Instance) (s : Name → Prop) : Marks :=
  fun x z => s x ∧ z = basic A x

theorem plain_iff : Made A s (plain A s) ↔ Can (world A) s (basic A) := by
  constructor
  · rintro ⟨l,h,ml⟩
    refine h.congr (fun _ => Iff.rfl) ?_
    intro x y hx hy eq
    rw [← (ml x hx).2,← (ml y hy).2,eq]
  · exact fun h => ⟨_,h,fun _ hx => ⟨hx,rfl⟩⟩

def atPos (o : Order A) (a : Piece A) := o.start a.j + a.k
def live (a : Piece A) := a.k < 14*A.a a.j

theorem pos_bounds (o : Order A) (a : Piece A) : 0 < atPos o a ∧ atPos o a ≤ slots A := by
  unfold atPos
  have := a.hk
  have := a.bound
  have := o.fits a.j a.hj
  omega

theorem parity (ha : atPos o a = i+1) : a.k % 2 = (i+1) % 2 := by
  have := o.even a.j
  unfold atPos at ha
  omega

theorem cut_live (ha : atPos o a = i+1) (hl : live a) : ¬width A ∣ i+1 := by
  intro dv
  exact ne_of_lt hl (o.cut a (show width A ∣ atPos o a by rw [ha]; exact dv))

theorem last_cut (A : Instance) : width A ∣ slots A := by
  rw [slots_width]
  exact dvd_mul_left _ _

def clockBatch (A : Instance) (c r : ℕ) (x : Name) :=
  ∃ v ∈ clockGroup A r, x = bv c (clock r v)
def itemBatch (c : ℕ) (a : Piece A) (x : Name) :=
  ∃ g ∈ itemRoles, x = bv c (Z a g)
def centerBatch (c i : ℕ) (a : Piece A) (x : Name) :=
  clockBatch A c (2*i+1) x ∨ itemBatch c a x

def past (o : Order A) (c r i : ℕ) (x : Name) :=
  seed A c x ∨ (∃ j, j ≤ r ∧ clockBatch A c j x) ∨
    ∃ b : Piece A, atPos o b ≤ i ∧ itemBatch c b x

abbrev doneX (o : Order A) (c i : ℕ) := past o c (2*i) i
abbrev doneY (o : Order A) (c i : ℕ) := past o c (2*i+1) (i+1)

theorem clockSmall (A : Instance) (c r : ℕ) : Can (world A) (clockBatch A c r) id := by
  refine Can.small ((clockGroup A r).map (fun v => bv c (clock r v))) ?_ ?_
  · rw [List.length_map]
    exact (Size.clock_size _ _).trans (by decide)
  · rintro _ ⟨v,hv,rfl⟩
    exact List.mem_map.mpr ⟨v,hv,rfl⟩

theorem centerSmall (c i : ℕ) (a : Piece A) : Can (world A) (centerBatch c i a) id := by
  refine Can.small (((clockGroup A (2*i+1)).map (fun v => bv c (clock (2*i+1) v))) ++
    itemRoles.map (fun g => bv c (Z a g))) ?_ ?_
  · rw [List.length_append,List.length_map,List.length_map]
    simp only [clockGroup,show (2*i+1)%2 = 1 by omega,if_true]
    decide
  · rintro _ (⟨v,hv,rfl⟩|⟨g,hg,rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨g,hg,rfl⟩)

theorem seed_ne (h : seed A c x) (v) : x ≠ bv c v := by
  rintro rfl
  simp [seed,beforeCopy,bv] at h

theorem clockDisj (x : Name) (hx : past o c r i x) (hy : clockBatch A c (r+1) x) : False := by
  obtain ⟨v,hv,rfl⟩ := hy
  rcases hx with hs|⟨j,le,w,_,eq⟩|⟨b,_,g,_,eq⟩
  · exact seed_ne hs _ rfl
  · simp [bv] at eq; omega
  · simp [bv,Z] at eq

theorem centerDisj (ha : atPos o a = i+1) (x : Name)
    (hx : doneX o c i x) (hy : centerBatch c i a x) : False := by
  rcases hy with h|⟨g,_,rfl⟩
  · exact clockDisj x hx h
  · rcases hx with hs|⟨j,_,w,_,eq⟩|⟨b,le,u,_,eq⟩
    · exact seed_ne hs _ rfl
    · simp [bv,Z] at eq
    · simp [bv,Z] at eq
      obtain rfl : a = b := Piece.ext eq.1 eq.2.1
      omega

theorem centerUnion (ha : atPos o a = i+1) (x : Name) :
    doneY o c i x ↔ doneX o c i x ∨ centerBatch c i a x := by
  constructor
  · rintro (hs|⟨j,le,h⟩|⟨b,le,h⟩)
    · exact .inl (.inl hs)
    · rcases le.eq_or_lt with rfl|lt
      · exact .inr (.inl h)
      · exact .inl (.inr (.inl ⟨j,by omega,h⟩))
    · rcases le.eq_or_lt with eq|lt
      · obtain rfl : b = a := o.unique _ _ (eq.trans ha.symm)
        exact .inr (.inr h)
      · exact .inl (.inr (.inr ⟨b,by omega,h⟩))
  · rintro ((hs|⟨j,le,h⟩|⟨b,le,h⟩)|(h|h))
    · exact .inl hs
    · exact .inr (.inl ⟨j,by omega,h⟩)
    · exact .inr (.inr ⟨b,by omega,h⟩)
    · exact .inr (.inl ⟨_,le_rfl,h⟩)
    · exact .inr (.inr ⟨a,ha.le,h⟩)

theorem closeUnion (x : Name) :
    doneX o c (i+1) x ↔ doneY o c i x ∨ clockBatch A c (2*(i+1)) x := by
  constructor
  · rintro (hs|⟨j,le,h⟩|h)
    · exact .inl (.inl hs)
    · rcases le.eq_or_lt with rfl|lt
      · exact .inr h
      · exact .inl (.inr (.inl ⟨j,by omega,h⟩))
    · exact .inl (.inr (.inr h))
  · rintro ((hs|⟨j,le,h⟩|h)|h)
    · exact .inl hs
    · exact .inr (.inl ⟨j,by omega,h⟩)
    · exact .inr (.inr h)
    · exact .inr (.inl ⟨_,le_rfl,h⟩)

/-- The only off-base colors after Xᵢ are the two tokens and, if its
successor is still to come, the last path vertex. -/
inductive AtX (o : Order A) (c i : ℕ) : Marks
  | prior (x : Name) (hx : seed A c x) : AtX o c i x (basic A x)
  | clk (r : ℕ) (v : Clock) (le : r ≤ 2*i) (hv : v ∈ clockGroup A r)
      (free : r = 2*i → ∀ t, v ≠ Clock.w t) :
      AtX o c i (bv c (clock r v)) (base (clockSig A r v).1)
  | tok (t : Bool) (hi : i < slots A) : AtX o c i (bv c (W i t)) (token t)
  | itm (b : Piece A) (g : Role) (hg : g ∈ itemRoles) (le : atPos o b ≤ i)
      (free : atPos o b = i → live b → g ≠ b1) : AtX o c i (bv c (Z b g)) (base g)
  | tip (b : Piece A) (hb : atPos o b = i) (hl : live b) : AtX o c i (bv c (P b)) path

/-- At the center of position i+1, the demands share the tokens' colors,
and the new u-vertex is kept separate until the next X-group. -/
inductive AtY (o : Order A) (c i : ℕ) : Marks
  | prior (x : Name) (hx : seed A c x) : AtY o c i x (basic A x)
  | clk (r : ℕ) (v : Clock) (le : r ≤ 2*i+1) (hv : v ∈ clockGroup A r)
      (free : r = 2*i → ∀ t, v ≠ Clock.w t) (old : r = 2*i+1 → v ≠ Clock.u) :
      AtY o c i (bv c (clock r v)) (base (clockSig A r v).1)
  | tok (t : Bool) : AtY o c i (bv c (W i t)) (token t)
  | current : AtY o c i (bv c (U i)) reader
  | itm (b : Piece A) (g : Role) (hg : g ∈ itemRoles) (le : atPos o b ≤ i+1)
      (free : atPos o b = i+1 → live b → g ≠ b1)
      (old : atPos o b = i+1 → ¬demand g) : AtY o c i (bv c (Z b g)) (base g)
  | dem (b : Piece A) (hb : atPos o b = i+1) (t : Bool) : AtY o c i (bv c (D b t)) (token t)
  | tip (b : Piece A) (hb : atPos o b = i+1) (hl : live b) : AtY o c i (bv c (P b)) path

end Lax334601Proofs.Upper
