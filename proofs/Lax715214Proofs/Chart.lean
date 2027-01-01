import Lax715214Proofs.AlignComplete
import Lax715214Proofs.Hierarchy

/-! The dynamic program. States are triples of a cut side, its anchors,
and a trace. Transitions use two smaller cut sides or forget anchors.
We compute the least set of derivable states. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}

abbrev Entry := Vertices × Vertices × Trace

def space (E L : Edges) (V : Vertices) (F : Family) (n : ℕ) : Finset Entry :=
  F.biUnion fun X => (choices 2220 X).biUnion fun A =>
    (traces (alphabet E L V X A) n).image (fun t => (X,A,t))

def projectWords (Z : Finset Entry) : Finset Trace := Z.image (fun w => w.2.2)

def inference (E L : Edges) (V : Vertices) (P₀ : Family) (F : Finset Trace)
    (R : Finset Entry) (t : Entry) :=
  (t.2.1 = t.1 ∧ ∀ f ∈ frames t.2.2, Base E L V t.1 P₀ f) ∨
  (∃ u ∈ R, t.1 = u.1 ∧ t.2.1 ⊆ u.2.1 ∧ (u.2.2,t.2.2) ∈ hiddenPairs E t.2.1 F) ∨
  ∃ u ∈ R, ∃ v ∈ R, t.1 = u.1 ∪ v.1 ∧ t.2.1 = u.2.1 ∪ v.2.1 ∧ Disjoint u.1 v.1 ∧
    (u.2.2,v.2.2,t.2.2) ∈ triples E V u.1 v.1 u.2.1 v.2.1 P₀ F

def chart (E L : Edges) (V : Vertices) (P₀ : Family) (Z : Finset Entry) :=
  closure Z (inference E L V P₀ (projectWords Z))

def output (E L : Edges) (V : Vertices) (P₀ : Family) (Z : Finset Entry) :=
  ((chart E L V P₀ Z).filter (fun t => t.1 = V ∧ (∀ f ∈ frames t.2.2, Root f) ∧
    Done t.2.2.1)).image (fun t => t.2.2.1)

variable {Z : Finset Entry} {P₀ F : Family} {n : ℕ} {t : Trace}

theorem mem_space : (X,A,t) ∈ space E L V F n ↔
    X ∈ F ∧ A ⊆ X ∧ A.card ≤ 2220 ∧ t ∈ traces (alphabet E L V X A) n := by
  simp only [space,mem_biUnion,mem_image,Prod.mk.injEq,mem_choices]
  constructor
  · rintro ⟨Y,y,B,⟨b,k⟩,s,h,rfl,rfl,rfl⟩
    exact ⟨y,b,k,h⟩
  exact fun ⟨x,b,c,h⟩ => ⟨_,x,_,⟨b,c⟩,_,h,rfl,rfl,rfl⟩

theorem mem_projectWords (h : (X,A,t) ∈ Z) : t ∈ projectWords Z :=
  mem_image.mpr ⟨_,h,rfl⟩

theorem chart_sub (E L : Edges) (V : Vertices) (P₀ : Family) (Z : Finset Entry) :
    chart E L V P₀ Z ⊆ Z := closure_sub _ _

theorem chart_sound (p : Parts V P₀) (sub : ∀ X ∈ F, X ⊆ V)
    (m : (X,A,t) ∈ chart E L V P₀ (space E L V F n)) :
    Sound E L V X A P₀ t := by
  apply closure_induction (p := fun u => Sound E L V u.1 u.2.1 P₀ u.2.2) m
  rintro R le ih ⟨X,A,t⟩ u op
  obtain ⟨x,ax,_,tr⟩ := mem_space.mp u
  have xv := sub X x
  rcases op with ⟨e,base⟩|⟨⟨Y,B,s⟩,w,eq,ba,k⟩|⟨⟨Y,B,s⟩,w,⟨Z,D,r⟩,z,eq,ac,d,k⟩
  · change A = X at e
    subst A
    exact ⟨_,Base.live p xv (mem_traces.mp tr).2.2 base⟩
  · change X = Y at eq
    subst X
    obtain ⟨P,hp⟩ := ih _ w
    exact ⟨P,hide_sound xv (mem_space.mp (le w)).2.1 ba k hp⟩
  change X = Y ∪ Z at eq
  change A = B ∪ D at ac
  subst X A
  obtain ⟨P,hp⟩ := ih _ w
  obtain ⟨Q,hq⟩ := ih _ z
  exact ⟨_,add_sound p xv d (mem_space.mp (le w)).2.1 (mem_space.mp (le z)).2.1 k hp hq⟩

theorem output_sound (p : Parts V P₀) (sub : ∀ X ∈ F, X ⊆ V)
    (m : f ∈ output E L V P₀ (space E L V F n)) :
    ∃ Q, Reach E P₀ Q ∧ Q.card ≤ 4 ∧
      ∃ A ⊆ V, far Q A = ∅ ∧ Inside E L V V A Q f := by
  obtain ⟨⟨X,A,t⟩,u,rfl⟩ := mem_image.mp m
  obtain ⟨z,e,h,d⟩ := mem_filter.mp u
  change X = V at e
  subst X
  have av := (mem_space.mp (chart_sub _ _ _ _ _ z)).2.1
  obtain ⟨Q,q⟩ := chart_sound p sub z
  obtain ⟨all,l⟩ := d.endpoints q.real
  exact ⟨Q,q.reach av p h,l,A,av,all,q.real.inside⟩

variable {s r : Trace}

theorem chart_leaf (z : (X,X,t) ∈ Z) (base : ∀ f ∈ frames t, Base E L V X P₀ f) :
    (X,X,t) ∈ chart E L V P₀ Z :=
  closure_closed z (.inl ⟨rfl,base⟩)

theorem chart_hide (z : (X,B,t) ∈ Z) (ba : B ⊆ A)
    (u : (X,A,s) ∈ chart E L V P₀ Z) (op : (s,t) ∈ hiddenPairs E B (projectWords Z)) :
    (X,B,t) ∈ chart E L V P₀ Z :=
  closure_closed z (.inr (.inl ⟨_,u,rfl,ba,op⟩))

theorem chart_add (z : (X ∪ Y,A ∪ B,t) ∈ Z) (d : Disjoint X Y)
    (u : (X,A,r) ∈ chart E L V P₀ Z) (v : (Y,B,s) ∈ chart E L V P₀ Z)
    (op : (r,s,t) ∈ triples E V X Y A B P₀ (projectWords Z)) :
    (X ∪ Y,A ∪ B,t) ∈ chart E L V P₀ Z :=
  closure_closed z (.inr (.inr ⟨_,u,_,v,rfl,rfl,d,op⟩))

end
end Lax715214Proofs
