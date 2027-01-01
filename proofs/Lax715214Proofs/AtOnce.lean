import Lax715214Proofs.SingleTrial

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B C D T S J R : Vertices} {P Q L K M bags : Family}
    {k i j : ℕ} {H : History E V}

theorem Scene.at_once {G : ℕ → Vertices} (s : Scene H S T J bags L j)
    (g : Gathering H L i j A X C K) (f : Follows H G) (eq : G i = A)
    (h : AtOnce G K i j) : Accept E (V ∪ T) := by
  subst A
  obtain ⟨D,m,r,ir,rj,dis,done⟩ := h
  have d := g.donors m
  have c := g.early
  have dn := (comp_conn (s.members d)).1
  obtain ⟨v,u⟩ := dn
  have hc := g.held.trans (f.2 ir)
  have old := s.early rj.le
  have now := s.early rj
  have p := H.parts r
  have q := H.parts (r+1)
  have l := f.2 (Nat.le_succ r)
  have n : G r ≠ G (r+1) := fun e => disjoint_left.mp dis u (e.symm ▸ done u)
  obtain ⟨Y,y,ne,step,join⟩ := Move.absorb p (H.move r) (f.1 _) (f.1 _) l n
  have dy : D ⊆ Y := fun _ a => (mem_union.mp (join ▸ done a : _ ∈ G r ∪ Y)).resolve_left
    (disjoint_left.mp dis a)
  have sub := now.calm.separated q (f.1 _) (done u) (s.dv d u)
  have cd := hc.trans l
  have broad := broad_of_two (s.members d) (s.members c)
    (fun e => disjoint_left.mp dis u (hc (e ▸ u))) sub
    (by rw [inter_eq_left.mpr done];exact ⟨_,u⟩) (by rw [inter_eq_left.mpr cd];exact (comp_conn (s.members c)).1)
  let R := near (H.part r) (varying E S C)
  have pins : R ⊆ H.part r := near_subset _ _
  have ps : flat R ⊆ varying E S C := by
    intro w a
    obtain ⟨Z,z,k⟩ := mem_flat.mp a
    obtain ⟨t,_,b⟩ := mem_near.mp z
    exact (old.calm.change (s.support c)).varying_block t (mem_inter.mp b).1 (mem_inter.mp b).2 k
  have rs := ps.trans (varying_sub _ _ _)
  have red {Z} (z : Z ∈ R) :
      Z ∈ redSet E (H.part r) (G r) ∧ Z ∈ redSet E (H.part r) Y := by
    obtain ⟨a,w,b⟩ := mem_near.mp z
    obtain ⟨t,k⟩ := mem_inter.mp b
    have ws := (mem_varying.mp k).1
    have out : w ∉ G (r+1) := fun e => (mem_sdiff.mp (sub e)).2 ws
    have kd : w ∈ varying E S D := by rw [varying_eq (s.support d),← varying_eq (s.support c)];exact k
    exact ⟨mem_redSet.mpr ⟨a,fun e => out (l (e ▸ t)),
      (mem_varying.mp k).2.mono hc (singleton_subset_iff.mpr t)⟩,
      mem_redSet.mpr ⟨a,fun e => out (by rw [join];exact mem_union_right _ (e ▸ t)),
        (mem_varying.mp kd).2.mono dy (singleton_subset_iff.mpr t)⟩⟩
  have size := (card_le_card (show R ⊆ redSet E (H.part r) (G r) from
    fun _ z => (red z).1)).trans (H.width r (f.1 _))
  have run := old.no_buffer d pins rs size
    (old.whole_play c d f g.held ir (g.avoids D m) dis y dy pins ps)
  apply now.whole_end c (f.1 _) broad cd run
  · intro Z z
    obtain ⟨a,b⟩ := red z
    obtain ⟨x,nx,rx⟩ := mem_redSet.mp a
    obtain ⟨_,ny,ry⟩ := mem_redSet.mp b
    rw [step,join]
    exact Only.after (H.width r) x (f.1 _) y ne nx ny rx.symm ry.symm
  intro Z z
  rw [← varying_eq (s.support c)] at z
  obtain ⟨a,w,b⟩ := mem_near.mp z
  rw [step] at a
  refine mem_near.mpr ⟨?_,w,b⟩
  rcases mem_merge.mp a with e|e
  · rw [← join] at e
    exact ((mem_sdiff.mp (sub (e ▸ (mem_inter.mp b).1))).2 (mem_varying.mp (mem_inter.mp b).2).1).elim
  exact e.1

end
end Lax715214Proofs
