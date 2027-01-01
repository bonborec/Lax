import Lax715214Proofs.Alignment

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E L : Edges} {V W X Y Z A B T U K D : Vertices} {P Q R : Family}
    {f g h : Frame} {x y : ℕ}
variable {r s t u : Trace} {a b n : ℕ} {P₀ : Family}
variable {F : Finset Trace}

theorem first_eq (e : t.2 = []) : first t.1 = t :=
  Prod.ext rfl e.symm

theorem Trail.hide (tr : Trail E L V X A f P Q) (z : Hide E B f g) (xv : X ⊆ V)
    (ax : A ⊆ X) (ba : B ⊆ A) : Trail E L V X B g P Q := by
  induction tr with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨h.1,z.sound xv ax ba h.2⟩

theorem hide_sound (xv : X ⊆ V) (ax : A ⊆ X) (ba : B ⊆ A)
    (h : (s,t) ∈ hiddenPairs E B F) (z : Live E L V X A P₀ s P) :
    Live E L V X B P₀ t P := by
  let pred := fun w : Pairing => ∀ P, Live E L V X A P₀ w.1 P → Live E L V X B P₀ w.2 P
  refine accessible_induction (p := pred) h ?_ ?_ P z
  · intro w hide init P live
    obtain ⟨real,tr⟩ := live.origin init.1
    have start := Live.start (P₀ := P₀) (hide.sound xv ax ba real)
    rw [first_eq init.2] at start
    exact start.follow (tr.hide hide xv ax ba)
  rintro w y _ hide ⟨a,_,b,_,read,write,le⟩ ih P live
  obtain ⟨U,D,l,m,u,k⟩ := live.read read
  have move : Advance U D b := ⟨m.1,m.2.trans (Nat.add_le_add_left le _)⟩
  exact ((ih U l).step write move (hide.sound xv ax ba u)).follow (k.hide hide xv ax ba)

namespace AddFrame
variable (op : AddFrame E V X Y A B f g h) (sub : X ∪ Y ⊆ V)
    (dis : Disjoint X Y) (ax : A ⊆ X) (by' : B ⊆ Y)
include op sub dis ax by'

theorem trail_left (l : Real E L V X A P f) (r : Real E L V Y B Q g)
    (tr : Trail E L V X A f P R) :
    Trail E L V (X ∪ Y) (A ∪ B) h (glue P Q A B h.keys) (glue R Q A B h.keys) ∧
    Real E L V X A R f := by
  induction tr with
  | refl => exact ⟨.refl,l⟩
  | tail _ z ih =>
    have u := op.seam dis ax by' ih.2 r
    have v := op.seam dis ax by' z.2 r
    exact ⟨ih.1.tail ⟨u.silent_left v z.1,op.sound sub dis ax by' z.2 r⟩,z.2⟩

theorem trail_right (l : Real E L V X A P f) (r : Real E L V Y B Q g)
    (tr : Trail E L V Y B g Q R) :
    Trail E L V (X ∪ Y) (A ∪ B) h (glue P Q A B h.keys) (glue P R A B h.keys) ∧
    Real E L V Y B R g := by
  induction tr with
  | refl => exact ⟨.refl,r⟩
  | tail _ z ih =>
    have u := op.seam dis ax by' l ih.2
    have v := op.seam dis ax by' l z.2
    exact ⟨ih.1.tail ⟨u.silent_right v z.1,op.sound sub dis ax by' l z.2⟩,z.2⟩

theorem follow {P' Q' : Family} (l : Real E L V X A P f) (r : Real E L V Y B Q g)
    (tl : Trail E L V X A f P P') (tr : Trail E L V Y B g Q Q') :
    Trail E L V (X ∪ Y) (A ∪ B) h (glue P Q A B h.keys) (glue P' Q' A B h.keys) := by
  obtain ⟨t,l'⟩ := op.trail_left sub dis ax by' l r tl
  exact t.trans (op.trail_right sub dis ax by' l' r tr).1

end AddFrame

theorem add_sound (p : Parts V P₀) (sub : X ∪ Y ⊆ V) (dis : Disjoint X Y)
    (ax : A ⊆ X) (by' : B ⊆ Y) (h : (r,s,t) ∈ triples E V X Y A B P₀ F)
    (l : Live E L V X A P₀ r P) (u : Live E L V Y B P₀ s Q) :
    Live E L V (X ∪ Y) (A ∪ B) P₀ t (glue P Q A B t.1.keys) := by
  let pred := fun w : Triple => ∀ P Q, Live E L V X A P₀ w.1 P → Live E L V Y B P₀ w.2.1 Q →
    Live E L V (X ∪ Y) (A ∪ B) P₀ w.2.2 (glue P Q A B w.2.2.1.keys)
  refine accessible_induction (p := pred) h ?_ ?_ P Q l u
  · rintro w op ⟨i,j,k,m,n,eq⟩ P Q a b
    obtain ⟨left,tl⟩ := a.origin i
    obtain ⟨right,tr⟩ := b.origin j
    have init := op.sound sub dis ax by' left right
    have start : glue (restrict P₀ X) (restrict P₀ Y) A B w.2.2.1.keys = restrict P₀ (X ∪ Y) := by
      rw [eq,Marked.restore p sub m n dis]
    rw [start] at init
    have z := Live.start (P₀ := P₀) init
    rw [first_eq k,← start] at z
    exact z.follow (op.follow sub dis ax by' left right tl tr)
  rintro w y prev op ⟨_,_,_,_,_,_,i,j,k,sync⟩ ih P Q a b
  obtain ⟨P₁,P₂,l₁,ml,l₂,tl⟩ := a.read i
  obtain ⟨Q₁,Q₂,r₁,mr,r₂,tr⟩ := b.read j
  have old := prev.seam dis ax by' l₁.real r₁.real
  have curr := op.seam dis ax by' l₂ r₂
  have adv := old.advance curr ml mr sync
  exact ((ih P₁ Q₁ l₁ r₁).step k adv (op.sound sub dis ax by' l₂ r₂)).follow
    (op.follow sub dis ax by' l₂ r₂ tl tr)

end
end Lax715214Proofs
