import Lax715214Proofs.Overhang

namespace Lax715214Proofs
open Finset Classical
noncomputable section

structure Pinned (E : Edges) (W : Vertices) (P : Family) (X S : Vertices) : Prop where
  left : X ∈ P
  bx : Broad E W X
  pin : S ∈ redSet E P X
  out : ¬ S ⊆ W

variable {E : Edges} {V W X Y Z U A B M D T S : Vertices} {P Q L K : Family}
    {H : History E V} {i j : ℕ}

theorem Pinned.exit (_h : Pinned E W P X S) (p : Parts V P) (wv : W ⊆ V)
    (sep : Separated W P) (d : D ∈ comps E W) (m : Partial D X) :
    ∃ Y ∈ P, Y ≠ X ∧ Y ⊆ W ∧ Across E D X Y := by
  obtain ⟨u,i,v,k,e⟩ := (comp_conn d).exit m.1 m.2
  have vw := (comps_parts _ _).sub d (mem_inter.mp k).1
  obtain ⟨Y,y,s⟩ := p.cover (wv vw)
  exact ⟨Y,y,fun eq => (mem_sdiff.mp (mem_inter.mp k).2).2 (eq ▸ s),sep y s vw,
    _,i,_,mem_inter.mpr ⟨(mem_inter.mp k).1,s⟩,e⟩

theorem Pinned.pair (h : Pinned E W P X S) (p : Parts V P) (w : Width E P)
    (wv : W ⊆ V) (sep : Separated W P) (d : D ∈ comps E W) (t : T ∈ comps E W)
    (n : D ≠ T) (m : Partial D X) (k : Partial T X) :
    ∃ Y, Corridor E W P X Y S ∧ Across E D X Y := by
  obtain ⟨Y,y,yx,yw,e⟩ := h.exit p wv sep d m
  obtain ⟨Z,z,zx,zw,f⟩ := h.exit p wv sep t k
  have r := mem_redSet.mpr ⟨y,yx,h.bx.red yw e.link⟩
  have s := mem_redSet.mpr ⟨z,zx,h.bx.red zw f.link⟩
  have eq := (w.two h.left r h.pin (fun g => h.out (g ▸ yw)) s).resolve_right
    (fun g => h.out (g ▸ zw))
  subst Z
  exact ⟨Y,⟨h.left,y,h.bx,broad_of_two d t n yw e.symm.left f.symm.left,r,h.pin,h.out⟩,e⟩

def Follows (H : History E V) (P : ℕ → Vertices) :=
  (∀ t, P t ∈ H.part t) ∧ Monotone P

theorem block_follows (H : History E V) {x : ℕ} (a : x ∈ V) :
    Follows H (fun i => block (H.part i) x) :=
  ⟨fun _ => (H.parts _).has a,fun _ _ h => (H.refines h).block (H.parts _) (H.parts _) a⟩

theorem Follows.contact {R : ℕ → Vertices} (f : Follows H R)
    (le : i ≤ j) (no : Disjoint D (R i)) (yes : (D ∩ R j).Nonempty) :
    ∃ r, i ≤ r ∧ r+1 ≤ j ∧ Disjoint D (R r) ∧ (D ∩ R (r+1)).Nonempty := by
  obtain ⟨x,hx⟩ := (H.parts i).ne (f.1 i)
  have eq (t) (l : i ≤ t) := (H.parts t).block_eq (f.1 t) (f.2 l hx)
  rw [← eq _ le_rfl] at no
  rw [← eq _ le] at yes
  obtain ⟨r,l,k,a,b⟩ := first_contact H le no yes
  rw [eq r l] at a
  exact ⟨r,l,k,a,by rwa [← eq _ (Nat.le_succ_of_le l)]⟩

theorem Visit.no_overhang {R : ℕ → Vertices} (v : Visit R L i j D)
    (f : Follows H R) (wv : W ⊆ V) (sep : Separated W (H.part j))
    (d : D ∈ comps E W) (t : T ∈ comps E W)
    (pins : ∀ r, i ≤ r → r ≤ j → ∃ S, Pinned E W (H.part r) (R r) S)
    (m : (T ∩ R i).Nonempty) : T ⊆ R j := by
  by_contra no
  obtain ⟨k,a,b,part⟩ := v.time
  obtain ⟨r,l,u,start,after⟩ := f.contact a.le v.apart part.1
  have le := u.trans b.le
  have up := f.2 (Nat.le_succ r)
  have old := m.mono (inter_subset_inter (Subset.refl _) (f.2 l))
  have distinct : D ≠ T := fun e => no (e ▸ v.done)
  have sd := sep.earlier (H.refines le)
  obtain ⟨S,h⟩ := pins _ (Nat.le_succ_of_le l) le
  obtain ⟨Y,c,g⟩ := h.pair (H.parts _) (H.width _) wv sd d t distinct
    ⟨after,fun sub => part.2 (sub.trans (f.2 u))⟩
    ⟨old.mono (inter_subset_inter (Subset.refl _) up),fun sub => no (sub.trans (f.2 le))⟩
  obtain ⟨_,y⟩ := g.symm.left
  have yj := (H.refines le).to (H.parts j) c.right (f.1 _) (mem_inter.mp y).2
    (v.done (mem_inter.mp y).1)
  have change : R r ≠ R (r+1) := by
    obtain ⟨_,q⟩ := after
    exact fun e => disjoint_left.mp start (mem_inter.mp q).1 (e.symm ▸ (mem_inter.mp q).2)
  obtain ⟨A,z,n,step,eq⟩ := (H.move r).absorb (H.parts r) (f.1 _) (f.1 _) up change
  rw [eq] at c g
  have e := g.split.resolve_left (fun k => by
    obtain ⟨_,q⟩ := k.left
    exact disjoint_left.mp start (mem_inter.mp q).1 (mem_inter.mp q).2)
  exact c.overhang H wv sd d t distinct (f.1 _) z n step e old (fun sub =>
    no (sub.trans (union_subset (eq ▸ f.2 le) yj)))

end
end Lax715214Proofs
