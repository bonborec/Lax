import Lax715214Proofs.BandTestCost

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget
open scoped Classical

variable {V X Y Z : Type} {E R : Rel V} {p q : V → Prop} {k d : ℕ} {a b : V}

theorem Cap.represent (h : Cap R p k) (eq : Equivalence R)
    (find : ∀ x, q x → ∃ y, R x y ∧ p y) : Cap R q k := by
  obtain ⟨s,a,b⟩ := h
  refine ⟨s,a,fun x hx => ?_⟩
  obtain ⟨y,r,hy⟩ := find x hx
  obtain ⟨z,hz,g⟩ := b y hy
  exact ⟨z,hz,eq.trans r g⟩

theorem cap_direct (eq : Equivalence R) (s : Finset X) (f : X → V) :
    Cap R (fun x => ∃ i ∈ s, x = f i) s.card :=
  cap_image _ f (by rintro _ ⟨i,hi,rfl⟩; exact ⟨i,hi,eq.refl _⟩)

theorem cap_index (s : Finset X) (g : Y → X) (f : Y → V) (w : Y → Prop)
    (small : ∀ y, w y → g y ∈ s)
    (ident : ∀ a b, w a → w b → g a = g b → R (f a) (f b)) :
    Cap R (fun v => ∃ y, w y ∧ v = f y) s.card := by
  rw [← Nat.mul_one s.card]
  apply cap_fin s (fun i v => ∃ y, w y ∧ g y = i ∧ v = f y)
  · intro i _
    by_cases h : ∃ y, w y ∧ g y = i
    · obtain ⟨y,a,b⟩ := h
      apply cap_one (f y)
      rintro _ ⟨z,c,d,rfl⟩
      exact ident z y c a (d.trans b.symm)
    · apply cap_empty
      rintro _ ⟨y,a,b,_⟩
      exact h ⟨y,a,b⟩
  · rintro _ ⟨y,a,rfl⟩
    exact ⟨_,small _ a,y,a,rfl,rfl⟩

/-- An edge in a nonhomogeneous rectangle. -/
structure Crosses (E R : Rel V) (a b : V) : Prop where
  edge : E a b
  ne : ¬R a b
  miss : ∃ x y, R a x ∧ R b y ∧ ¬ E x y

theorem Crosses.impossible (h : Crosses E R a b)
    (all : ∀ x y, R a x → R b y → E x y) : False := by
  obtain ⟨x,y,r,s,n⟩ := h.miss
  exact n (all _ _ r s)

theorem Cap.red (h : Cap R p k) (eq : Equivalence R) (x : V)
    (pick : ∀ a b, R x a → Crosses E R a b → ∃ c, R b c ∧ p c) :
    Cap R (mixed E R x) k := by
  apply h.represent eq
  rintro y ⟨ne,⟨u,v,r,s,no⟩,⟨a,b,t,z,e⟩⟩
  have ab : ¬ R a b := fun g => ne (eq.trans (eq.symm t) (eq.trans g z))
  obtain ⟨c,hc,m⟩ := pick a b (eq.symm t)
    ⟨e,ab,u,v,eq.trans t (eq.symm r),eq.trans z (eq.symm s),no⟩
  exact ⟨c,eq.trans (eq.symm z) hc,m⟩

theorem Cap.red_direct (h : Cap R p k) (eq : Equivalence R) (x : V)
    (pick : ∀ a b, R x a → Crosses E R a b → p b) :
    Cap R (mixed E R x) k :=
  h.red eq x fun a b r e => ⟨b,eq.refl _,pick a b r e⟩

theorem Cap.support (h : Cap R p k) (eq : Equivalence R) (x : V)
    (pick : ∀ a b, R x a → E a b → p b) :
    Cap R (mixed E R x) k :=
  h.red_direct eq x fun a b r e => pick a b r e.edge

section
variable {N : ℕ} {ρ : Var N → Bool} {R U : Rel (Vertex N)}

def key (ρ : Var N → Bool) (t : Triple N) : Triple N :=
  (t.1,if t.2 = some (ρ t.1) then none else t.2)

def label (f : Signal N → X) (g : Triple N → Y) (h : Guard N → Z) :
    Vertex N → Node X Y Z
  | sig s => sig (f s)
  | tri t => tri (g t)
  | gd a => gd (h a)

def tags (f : Signal N → X) (g : Triple N → Y) (h : Guard N → Z) :=
  By (label f g h)

theorem tags_eqv (f : Signal N → X) (g : Triple N → Y) (h : Guard N → Z) :
    Equivalence (tags f g h) := by_equiv _

theorem tag_ref {X' Y' Z' : Type} {f : Signal N → X} {g : Triple N → Y} {h : Guard N → Z}
    {f' : Signal N → X'} {g' : Triple N → Y'} {h' : Guard N → Z'}
    (a : ∀ s t, f s = f t → f' s = f' t)
    (b : ∀ s t, g s = g t → g' s = g' t)
    (c : ∀ s t, h s = h t → h' s = h' t) : Ref (tags f g h) (tags f' g' h') := by
  intro u v
  cases u <;> cases v <;> simp only [tags,By,label,Node.sig.injEq,Node.tri.injEq,Node.gd.injEq,
    reduceCtorEq,imp_self] <;> first | apply a | apply b | apply c

def Done (ρ : Var N → Bool) (R : Rel (Vertex N)) :=
  ∀ z, Chosen R z (ρ z)

def Aligned (R : Rel (Vertex N)) := ∀ p : Pos N, Paired R p
def Whole (R : Rel (Vertex N)) := ∀ x : Slot N, R (gd (x,false)) (gd (x,true))
def Fine (R : Rel (Vertex N)) := ∀ ⦃a b⦄, R (gd a) (gd b) → a.1 = b.1

structure Control (ρ : Var N → Bool) (R : Rel (Vertex N)) : Prop where
  eq : Equivalence R
  signal : ∀ s v, R (sig s) v → ∃ b, v = sig (s.1,b)
  triple : ∀ t v, R (tri t) v → ∃ u, v = tri u ∧ key ρ t = key ρ u
  guard : ∀ g v, R (gd g) v → ∃ h, v = gd h

theorem control_of {X : Type} {f : Guard N → X} (eq : Equivalence R)
    (le : Ref R (tags Prod.fst (key ρ) f)) : Control ρ R := by
  refine ⟨eq,?_,?_,?_⟩
  · intro s v h
    have := le h
    cases v <;> simp only [tags,By,label,Node.sig.injEq,reduceCtorEq] at this
    rename_i t
    exact ⟨t.2,by rw [this]⟩
  · intro t v h
    have := le h
    cases v <;> simp only [tags,By,label,Node.tri.injEq,reduceCtorEq] at this
    exact ⟨_,rfl,this⟩
  · intro g v h
    have := le h
    cases v <;> simp only [tags,By,label,Node.gd.injEq,reduceCtorEq] at this
    exact ⟨_,rfl⟩

theorem done_of {X Y : Type} {f : Signal N → X} {g : Guard N → Y}
    (le : Ref (tags f (key ρ) g) R) : Done ρ R :=
  fun z => le (by simp [tags,By,label,key])

theorem aligned_of {X Y : Type} {f : Triple N → X} {g : Guard N → Y}
    (le : Ref (tags Prod.fst f g) R) : Aligned R :=
  fun _ => le rfl

theorem fine_of {X Y : Type} {f : Signal N → X} {g : Triple N → Y}
    (le : Ref R (tags f g Prod.fst)) : Fine R :=
  fun _ _ h => Node.gd.inj (le h)

theorem Whole.bits (h : Whole R) (eq : Equivalence R) {a b : Guard N} (e : a.1 = b.1) :
    R (gd a) (gd b) := by
  rcases a with ⟨x,_|_⟩ <;> rcases b with ⟨y,_|_⟩ <;> change x = y at e <;> subst y
  · exact eq.refl _
  · exact h _
  · exact eq.symm (h _)
  · exact eq.refl _

end

end Lax715214Proofs.Band
