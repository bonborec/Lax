import Lax528502Proofs.SequenceRelations

namespace Lax715214Proofs.Band

open Lax228581.TwinWidth Lax528502.Fringes
open Lax528502Proofs.PartitionStages Lax528502Proofs.SequenceRelations
open Finset
open scoped Classical

variable {V X Y : Type} {E R U : Rel V} {s : Finset V} {p q : V → Prop} {d k l : ℕ}

/-- A bound on the number of equivalence classes meeting a predicate. -/
def Cap (R : Rel V) (p : V → Prop) (k : ℕ) : Prop :=
  ∃ s : Finset V, s.card ≤ k ∧ ∀ x, p x → ∃ y ∈ s, R x y

def Fits (E R : Rel V) (d : ℕ) := ∀ x, Cap R (mixed E R x) d

theorem Cap.weaken (h : Cap R p k) (le : k ≤ l) : Cap R p l := by
  obtain ⟨s,a,b⟩ := h
  exact ⟨s,a.trans le,b⟩

theorem Cap.sub (h : Cap R p k) (le : ∀ x, q x → p x) : Cap R q k := by
  obtain ⟨s,a,b⟩ := h
  exact ⟨s,a,fun x hx => b x (le x hx)⟩

theorem Cap.add (h : Cap R p k) (g : Cap R q l) : Cap R (fun x => p x ∨ q x) (k+l) := by
  obtain ⟨s,a,b⟩ := h
  obtain ⟨t,c,e⟩ := g
  refine ⟨s ∪ t,(card_union_le _ _).trans (Nat.add_le_add a c),?_⟩
  rintro x (h|h)
  · obtain ⟨y,hy,r⟩ := b x h
    exact ⟨y,mem_union_left _ hy,r⟩
  · obtain ⟨y,hy,r⟩ := e x h
    exact ⟨y,mem_union_right _ hy,r⟩

theorem cap_empty (no : ∀ x, ¬p x) : Cap R p k :=
  ⟨∅, Nat.zero_le _, fun x hx => (no x hx).elim⟩

theorem cap_one (y : V) (h : ∀ x, p x → R x y) : Cap R p 1 :=
  ⟨{y},by simp,fun x hx => ⟨y,by simp,h x hx⟩⟩

theorem cap_image (s : Finset X) (f : X → V) (h : ∀ x, p x → ∃ i ∈ s, R x (f i)) :
    Cap R p s.card := by
  refine ⟨s.image f,card_image_le,fun x hx => ?_⟩
  obtain ⟨i,hi,e⟩ := h x hx
  exact ⟨_,mem_image_of_mem f hi,e⟩

theorem cap_fin (s : Finset X) (q : X → V → Prop)
    (bounds : ∀ i ∈ s, Cap R (q i) k)
    (h : ∀ x, p x → ∃ i ∈ s, q i x) : Cap R p (s.card * k) := by
  induction s using Finset.induction_on generalizing p with
  | empty => exact cap_empty (fun x hx => by simpa using h x hx)
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha,Nat.add_mul,one_mul]
    have b := ih (p := fun x => ∃ i ∈ s, q i x)
      (fun i hi => bounds i (mem_insert_of_mem hi)) (fun _ hx => hx)
    apply (b.add (bounds _ (mem_insert_self ..))).sub
    intro x hx
    obtain ⟨i,hi,e⟩ := h x hx
    rcases mem_insert.mp hi with rfl | m
    · exact .inr e
    · exact .inl ⟨_,m,e⟩

theorem cap_fibers (s : Finset X) (f : V → X)
    (h : ∀ x, p x → f x ∈ s)
    (uni : ∀ x y, p x → p y → f x = f y → R x y) : Cap R p s.card := by
  rw [← Nat.mul_one s.card]
  apply cap_fin s (fun i x => p x ∧ f x = i) _ (fun x hx => ⟨_,h x hx,hx,rfl⟩)
  intro i _
  by_cases a : ∃ x, p x ∧ f x = i
  · obtain ⟨x,hx,e⟩ := a
    exact cap_one x fun y hy => uni y x hy.1 hx (hy.2.trans e.symm)
  · exact cap_empty fun x h => a ⟨x,h⟩

theorem Cap.lower (h : Cap R p k) (eq : Equivalence R) (s : Finset X) (f : X → V)
    (inc : ∀ i ∈ s, p (f i))
    (inj : ∀ i ∈ s, ∀ j ∈ s, R (f i) (f j) → i = j) : s.card ≤ k := by
  obtain ⟨t,le,g⟩ := h
  apply le_trans _ le
  rcases s.eq_empty_or_nonempty with h|⟨i,_⟩
  · simp [h]
  let : Nonempty V := ⟨f i⟩
  choose! w hw hr using fun i hi => g (f i) (inc i hi)
  apply card_le_card_of_injOn w (fun x hx => hw x hx)
  intro i hi j hj e
  exact inj i hi j hj (eq.trans (hr i hi) (eq.symm (by rw [e]; exact hr j hj)))

theorem Cap.pull (e : X ≃ V) (h : Cap R p k) :
    Cap (fun x y => R (e x) (e y)) (fun x => p (e x)) k := by
  obtain ⟨s,a,b⟩ := h
  refine ⟨s.image e.symm,card_image_le.trans a,fun x hx => ?_⟩
  obtain ⟨y,hy,r⟩ := b (e x) hx
  exact ⟨_,mem_image_of_mem e.symm hy,by simpa using r⟩

theorem Fits.pull (e : X ≃ V) (h : Fits E R d) :
    Fits (fun x y => E (e x) (e y)) (fun x y => R (e x) (e y)) d := by
  intro x
  apply ((h (e x)).pull e).sub
  rintro y ⟨ne,⟨a,b,c,g,m⟩,⟨u,v,w,t,j⟩⟩
  exact ⟨ne,⟨e a,e b,c,g,m⟩,⟨e u,e v,w,t,j⟩⟩

theorem mixed_of_diff {x y u v : V} (eq : Equivalence R) (rx : R u x) (ry : R v x)
    (ne : ¬R x y) (diff : ¬(E u y ↔ E v y)) : mixed E R x y := by
  refine ⟨ne,?_,?_⟩
  · by_cases h : E u y
    · exact ⟨v,y,ry,eq.refl _,fun g => diff (iff_of_true h g)⟩
    · exact ⟨u,y,rx,eq.refl _,h⟩
  · by_cases h : E u y
    · exact ⟨u,y,rx,eq.refl _,h⟩
    · exact ⟨v,y,ry,eq.refl _,by_contra fun g => diff (iff_of_false h g)⟩

theorem within_equiv {P : Family V} (h : Parts P) : Equivalence (within P) where
  refl x := by obtain ⟨A,m,v⟩ := h.cover x; exact ⟨A,m,v,v⟩
  symm := by rintro x y ⟨A,m,u,v⟩; exact ⟨A,m,v,u⟩
  trans := by
    rintro x y z ⟨A,m,u,v⟩ ⟨B,n,r,s⟩
    cases h.unique m n v r
    exact ⟨A,m,u,s⟩

theorem fits_within {P : Family V} {G : SimpleGraph V} (hp : Parts P) :
    Fits G.Adj (within P) d ↔ ∀ A ∈ P, redDegree G P A ≤ d := by
  constructor
  · intro fit A ha
    obtain ⟨x,hx⟩ := hp.nonempty _ ha
    rw [← red_count ha]
    have ne (B) (hb : B ∈ redNeighbors G P A) := hp.nonempty B (mem_redNeighbors.mp hb).2.1
    let : Nonempty V := ⟨x⟩
    choose! f hf using ne
    apply (fit x).lower (within_equiv hp) _ f
    · intro B hb
      exact (mixed_iff hp ha (mem_redNeighbors.mp hb).2.1 hx (hf B hb)).mpr (mem_redNeighbors.mp hb)
    · intro B hb C hc
      exact (within_eq hp (mem_redNeighbors.mp hb).2.1 (mem_redNeighbors.mp hc).2.1
        (hf B hb) (hf C hc)).mp
  · intro deg x
    obtain ⟨A,ha,hx⟩ := hp.cover x
    have ne (B) (hb : B ∈ redNeighbors G P A) := hp.nonempty B (mem_redNeighbors.mp hb).2.1
    let : Nonempty V := ⟨x⟩
    choose! f hf using ne
    apply Cap.weaken _ (by rw [red_count ha]; exact deg A ha : (redNeighbors G P A).card ≤ d)
    apply cap_image _ f
    intro y h
    obtain ⟨B,hb,hy⟩ := hp.cover y
    have red := mem_redNeighbors.mpr ((mixed_iff hp ha hb hx hy).mp h)
    exact ⟨B,red,B,hb,hy,hf _ red⟩

end Lax715214Proofs.Band
