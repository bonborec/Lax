import Lax715214Proofs.FixedPin

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V : Vertices}
structure Band (H : History E V) (S C : Vertices) (P : ℕ → Vertices) (i j : ℕ) : Prop where
  pin : ∀ t, i ≤ t → t ≤ j → Pinned E (V \ S) (H.part t) (P t) (varying E S C)
  full : ∀ t, i ≤ t → t ≤ j → ∀ x ∈ P t, ∀ y ∈ S, y ∉ varying E S C → Adj E x y

variable {W X Y Z U A B C D T S : Vertices} {F L : Family}
    {H : History E V} {P : ℕ → Vertices} {i j k n : ℕ}

theorem Visits.divide (v : Visits P F j i (k+n)) :
    ∃ b, Visits P F b i k ∧ Visits P F j b n := by
  induction k generalizing i with
  | zero =>
    rw [zero_add] at v
    exact ⟨i,.nil le_rfl,v⟩
  | succ k ih =>
    rw [Nat.succ_add] at v
    obtain ⟨b,_,h,u⟩ := v.split
    obtain ⟨c,r,s⟩ := ih u
    exact ⟨_,.cons h r,s⟩

theorem Band.restrict (h : Band H S C P i j) {a b : ℕ} (u : i ≤ a) (v : b ≤ j) :
    Band H S C P a b :=
  ⟨fun _ l r => h.pin _ (u.trans l) (r.trans v),fun _ l r => h.full _ (u.trans l) (r.trans v)⟩

theorem margins (f : Follows H P) (c : Calm E S C (H.part j)) (sv : S ⊆ V)
    (ne : (varying E S C).Nonempty) (nh : nbhd E V C = S)
    (l : F ⊆ comps E (V \ S)) (cc : C ∈ comps E (V \ S)) (held : C ⊆ P i)
    (v : Visits P F j i 10) :
    ∃ a b, i ≤ a ∧ b ≤ j ∧ Band H S C P a b ∧ Visits P F b a 8 := by
  obtain ⟨x,s⟩ := ne
  obtain ⟨a,D,start,z⟩ := v.split
  obtain ⟨b,mid,last⟩ := Visits.divide (k := 8) (n := 1) z
  obtain ⟨e,T,stop,tail⟩ := last.split
  obtain ⟨u,iu,ua,m⟩ := start.time
  obtain ⟨w,bw,we,r⟩ := stop.time
  have ab := mid.le
  have ej := tail.le
  have h (t) (it : i ≤ t) := held.trans (f.2 it)
  have calm (t) (tj : t ≤ j) := c.earlier (H.refines tj)
  have broad (t) (ut : u ≤ t) (tj : t ≤ j) : Broad E (V \ S) (P t) := by
    obtain ⟨_,q⟩ := (comp_conn cc).1
    have sub := (calm t tj).separated (H.parts t) (f.1 t) (h t (by omega) q)
      ((comps_parts _ _).sub cc q)
    have nd : D ≠ C := fun z => m.2 (z.symm ▸ h u iu.le)
    exact broad_of_two (l start.mem) cc nd sub
      (m.1.mono (inter_subset_inter (Subset.refl _) (f.2 ut)))
      ⟨_,mem_inter.mpr ⟨q,h t (by omega) q⟩⟩
  have left := (fixed_at_partial (H.parts u) (H.width u) (calm _ (by omega)) sv
    (f.1 u) (broad u le_rfl (by omega)) (h _ iu.le) s (l start.mem) m).1
  have right := (fixed_at_partial (H.parts w) (H.width w) (calm _ (by omega)) sv
    (f.1 w) (broad w (by omega) (by omega)) (h _ (by omega)) s (l stop.mem) r).2
  refine ⟨a,b,by omega,by omega,⟨?_,?_⟩,mid⟩
  · intro t at' tb
    have k := calm t (by omega)
    have mem := pin_persists (H.parts u) k (H.refines (by omega)) left
    have pin := pinned_of_row (H.parts t) k sv (f.1 t) (broad t (by omega) (by omega))
      (h _ (by omega)) s
    rwa [(H.parts t).block_eq mem s] at pin
  exact fun t _ _ => complete_before nh (h _ (by omega)) (f.2 (by omega)) right

end
end Lax715214Proofs
