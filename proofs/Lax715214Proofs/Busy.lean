import Lax715214Proofs.AtOnce

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

variable {G : ℕ → Vertices}

theorem Pinned.station (h : Pinned E W P X S) : S ∈ P := (mem_redSet.mp h.pin).1
theorem Pinned.pinned (h : Pinned E W P X S) : X ∈ redSet E P S :=
  mem_redSet.mpr ⟨h.left,(mem_redSet.mp h.pin).2.1.symm,(mem_redSet.mp h.pin).2.2.symm⟩

theorem busy_far (f : Follows H G) (le : i ≤ j)
    (pin : ∀ t, i ≤ t → t ≤ j → Pinned E W (H.part t) (G t) B)
    (busy : ∀ t, i ≤ t → t ≤ j → ¬ SpareAt H G B t)
    (y : Y ∈ redSet E (H.part i) B) (n : Y ≠ G i) : Disjoint Y (G j) := by
  obtain ⟨a,m,r⟩ := mem_redSet.mp y
  by_contra no
  obtain ⟨t,it,tj,dis,_,v⟩ := f.contact le ((H.parts i).disj a (f.1 _) n)
    (not_disjoint_iff_nonempty_inter.mp no)
  obtain ⟨u,h⟩ := mem_inter.mp v
  have p := H.parts t
  have l := Nat.le_succ t
  obtain ⟨Z,z,ne,step,join⟩ := Move.absorb p (H.move t) (f.1 _) (f.1 _) (f.2 l)
    (fun e => disjoint_left.mp dis u (e.symm ▸ h))
  have vz := (mem_union.mp (join ▸ h : _ ∈ G t ∪ Z)).resolve_left (disjoint_left.mp dis u)
  obtain ⟨U,b,g⟩ := H.refines it a
  obtain rfl := p.unique b z (g u) vz
  have fixed := pin t it (by omega)
  have by' : B ≠ U := by
    intro e
    exact disjoint_left.mp ((H.parts i).disj a (pin i le_rfl le).station m) u (e.symm ▸ g u)
  obtain ⟨_,x,red⟩ := mem_redSet.mp fixed.pinned
  apply busy (t+1) (by omega) tj
  unfold SpareAt
  rw [step,join]
  exact Only.after (H.width t) fixed.station (f.1 _) b ne x.symm by' red
    (r.mono (Subset.refl _) g)

structure Interval (H : History E V) (W B : Vertices) (G : ℕ → Vertices)
    (i j k : ℕ) : Prop where
  follows : Follows H G
  le : i ≤ j
  pin : ∀ t, i ≤ t → t ≤ j → Pinned E W (H.part t) (G t) B
  slots : (k = 2 ∧ SpareAt H G B i) ∨ (k = 1 ∧ ∀ t, i ≤ t → t ≤ j → ¬ SpareAt H G B t)

namespace Interval
variable (h : Interval H W B G i j k)
include h

theorem cost : k = 1 ∨ k = 2 := h.slots.elim (fun a => .inr a.1) (fun a => .inl a.1)

theorem clean (dis : Disjoint D (G i)) (l : D ⊆ G j)
    (x : X ∈ H.part i) (m : (D ∩ X).Nonempty) : ¬ Red E B X := by
  intro r
  obtain ⟨_,a⟩ := m
  obtain ⟨u,v⟩ := mem_inter.mp a
  have pin := h.pin i le_rfl h.le
  have n : X ≠ G i := fun e => disjoint_left.mp dis u (e ▸ v)
  have y : X ∈ redSet E (H.part i) B := by
    refine mem_redSet.mpr ⟨x,?_,r⟩
    intro e
    have jpin := h.pin j h.le le_rfl
    exact (mem_redSet.mp jpin.pin).2.1
      ((H.parts j).unique jpin.station jpin.left (e ▸ v) (l u))
  rcases h.slots with g|g
  · exact n (g.2 y)
  exact disjoint_left.mp (busy_far h.follows h.le h.pin g.2 y n) v (l u)

theorem legal (l : D ⊆ G j) {t : ℕ} (a : i ≤ t) (b : t ≤ j) :
    Legal E {B} k (restrict (H.part t) D) := by
  have m := h.pin t a b
  have u := h.pin j h.le le_rfl
  have d := ((H.parts j).disj u.station u.left (mem_redSet.mp u.pin).2.1).mono_right l
  rcases h.slots with ⟨rfl,_⟩|⟨rfl,busy⟩
  · exact projection_two (H.parts t) (H.width t) m.station (Subset.refl _) d
  have ex : ∃ Z ∈ redSet E (H.part t) B, Z ≠ G t := by
    by_contra! no
    exact busy t a b (fun _ z => no _ z)
  obtain ⟨Z,z,n⟩ := ex
  exact projection_one (H.parts t) (H.width t) m.station (Subset.refl _) d z
    ((busy_far h.follows b (fun r x => h.pin r (a.trans x))
      (fun r x => busy r (a.trans x)) z n).mono_right l)

end Interval
end
end Lax715214Proofs
