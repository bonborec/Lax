import Lax715214Proofs.Bijection

/-! Transporting continuations between quotients. A rectangle in the
target may have fewer colors. This allows transporting a continuation
after a projection or after replacing a family of parts. -/

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E F : Edges} {V W X Y A B : Vertices} {P Q R T : Family}
    {b : Vertices → Vertices}

def spread (P : Family) (b : Vertices → Vertices) (X : Vertices) :=
  (near P X).biUnion b

def exchange (P : Family) (b : Vertices → Vertices) (R : Family) :=
  R.image (spread P b)

theorem spread_mem (p : Parts V P) (r : Parts V R) (u : Refines P R)
    (x : X ∈ R) {v : ℕ} : v ∈ spread P b X ↔ ∃ A ∈ P, A ⊆ X ∧ v ∈ b A := by
  constructor
  · intro h
    obtain ⟨A,a,m⟩ := mem_biUnion.mp h
    obtain ⟨a,y,t⟩ := mem_near.mp a
    exact ⟨A,a,u.to r a x (mem_inter.mp t).1 (mem_inter.mp t).2,m⟩
  rintro ⟨A,a,l,m⟩
  exact mem_biUnion.mpr ⟨A,mem_near.mpr ⟨a,by rw [inter_eq_left.mpr l];exact p.ne a⟩,m⟩

theorem spread_mono (P : Family) (b : Vertices → Vertices) (l : X ⊆ Y) :
    spread P b X ⊆ spread P b Y := by
  intro v h
  obtain ⟨A,a,m⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨A,near_mono P l a,m⟩

theorem spread_self (p : Parts V P) (a : A ∈ P) (b : Vertices → Vertices) :
    spread P b A = b A := by
  ext v
  rw [spread_mem p p (.refl _) a]
  exact ⟨fun ⟨B,h,l,m⟩ => p.eq h a l ▸ m,fun m => ⟨_,a,Subset.rfl,m⟩⟩

theorem exchange_self (p : Parts V P) (k : Bij P Q b) : exchange P b P = Q :=
  (image_congr (fun _ h => spread_self p h b)).trans k.image

theorem exchange_parts (p : Parts V P) (q : Parts W Q) (k : Bij P Q b)
    (r : Parts V R) (u : Refines P R) :
    Parts W (exchange P b R) ∧ Bij R (exchange P b R) (spread P b) := by
  have ne (X) (x : X ∈ R) : (spread P b X).Nonempty := by
    obtain ⟨v,hv⟩ := r.ne x
    obtain ⟨A,a,m⟩ := p.cover (r.sub x hv)
    obtain ⟨w,hw⟩ := q.ne (k.mem a)
    exact ⟨w,(spread_mem p r u x).mpr ⟨_,a,u.to r a x m hv,hw⟩⟩
  have uniq (X Y) (x : X ∈ R) (y : Y ∈ R) (v) (a : v ∈ spread P b X)
      (d : v ∈ spread P b Y) : X = Y := by
    obtain ⟨A,h,l,m⟩ := (spread_mem p r u x).mp a
    obtain ⟨B,g,j,n⟩ := (spread_mem p r u y).mp d
    obtain rfl := k.inj h g (q.unique (k.mem h) (k.mem g) m n)
    obtain ⟨_,w⟩ := p.ne h
    exact r.unique x y (l w) (j w)
  have bij : Bij R (exchange P b R) (spread P b) := by
    apply Bij.of_inj
    intro X Y x y e
    obtain ⟨v,m⟩ := ne X x
    exact uniq X Y x y v m (e ▸ m)
  refine ⟨⟨?_,?_,?_,?_⟩,bij⟩
  · intro A a
    obtain ⟨X,x,rfl⟩ := bij.onto a
    exact ne X x
  · intro A a v m
    obtain ⟨X,x,rfl⟩ := bij.onto a
    obtain ⟨_,h,_,t⟩ := (spread_mem p r u x).mp m
    exact q.sub (k.mem h) t
  · intro v m
    obtain ⟨B,g,h⟩ := q.cover m
    obtain ⟨A,a,rfl⟩ := k.onto g
    obtain ⟨X,x,l⟩ := u a
    exact ⟨_,bij.mem x,(spread_mem p r u x).mpr ⟨_,a,l,h⟩⟩
  intro A B a d v m n
  obtain ⟨X,x,rfl⟩ := bij.onto a
  obtain ⟨Y,y,rfl⟩ := bij.onto d
  rw [uniq _ _ x y v m n]

theorem exchange_move (p : Parts V P) (q : Parts W Q) (k : Bij P Q b)
    (r : Parts V R) (u : Refines P R) (m : Move R T) :
    Move (exchange P b R) (exchange P b T) := by
  obtain ⟨a,i⟩ := exchange_parts p q k r u
  obtain ⟨d,j⟩ := exchange_parts p q k (r.move m) (u.trans m.refines)
  refine Refines.move ?_ a d ?_
  · intro A h
    obtain ⟨X,x,rfl⟩ := i.onto h
    obtain ⟨Y,y,l⟩ := m.refines x
    exact ⟨_,j.mem y,spread_mono _ _ l⟩
  rw [← i.card,← j.card]
  exact (m.advance r).2

structure Simulates (E F : Edges) (P Q : Family) (b : Vertices → Vertices) : Prop where
  bij : Bij P Q b
  sub : ∀ ⦃X⦄, X ∈ P → ∀ ⦃Y⦄, Y ∈ P → X ≠ Y → color F (b X) (b Y) ⊆ color E X Y

theorem Simulates.width (h : Simulates E F P Q b) (w : Width E P) : Width F Q := by
  intro X x
  obtain ⟨A,a,rfl⟩ := h.bij.onto x
  apply le_trans _ (w a)
  apply card_le_card_of_surjOn b
  intro Y y
  obtain ⟨d,n,c⟩ := mem_redSet.mp y
  obtain ⟨B,g,rfl⟩ := h.bij.onto d
  have ne : B ≠ A := fun e => n (congrArg b e)
  have l := h.sub a g ne.symm
  exact ⟨B,mem_redSet.mpr ⟨g,ne,l c.1,l c.2⟩,rfl⟩

theorem Simulates.coarsen (h : Simulates E F P Q b) (p : Parts V P) (q : Parts W Q)
    (r : Parts V R) (u : Refines P R) :
    Simulates E F R (exchange P b R) (spread P b) := by
  refine ⟨(exchange_parts p q h.bij r u).2,?_⟩
  intro X x Y y ne i m
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_color.mp m
  obtain ⟨A,a,l,s⟩ := (spread_mem p r u x).mp hv
  obtain ⟨B,d,t,z⟩ := (spread_mem p r u y).mp hw
  have ab : A ≠ B := by
    rintro rfl
    obtain ⟨_,m⟩ := p.ne a
    exact ne (r.unique x y (l m) (t m))
  exact color_mono E l t (h.sub a d ab (ink_mem F s z))

theorem Simulates.replay (h : Simulates E F P Q b) (p : Parts V P) (q : Parts W Q)
    (z : Reach E P R) : Reach F Q (exchange P b R) := by
  induction z with
  | start w =>
    rw [exchange_self p h.bij]
    exact .start (h.width w)
  | snoc z j w ih =>
    exact ih.move (exchange_move p q h.bij (z.parts p) z.refines (.inr j))
      ((h.coarsen p q ((z.parts p).join j) (z.refines.trans j.refines)).width w)

def Finish (E : Edges) (P : Family) := ∃ Q, Reach E P Q ∧ Q.card ≤ 1

theorem Simulates.finish (h : Simulates E F P Q b) (p : Parts V P) (q : Parts W Q)
    (z : Finish E P) : Finish F Q := by
  obtain ⟨R,k,l⟩ := z
  exact ⟨_,h.replay p q k,card_image_le.trans l⟩

end
end Lax715214Proofs
