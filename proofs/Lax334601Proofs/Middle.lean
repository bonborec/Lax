import Lax334601Proofs.Center

namespace Lax334601Proofs.Upper
open Lax334601Proofs.Indexing Body Role Vertex Reduction Atom Build Chain
open Scene
open Shade
variable {A : Instance} {o : Order A} {a b : Piece A} {i j k r c : ℕ} {x y : Name}
attribute [local irreducible] Reduction.output
variable {g : Role} {v : Clock} {z z' : Shade}

theorem guard_cross (_hi : i < slots A) {g : Role} (h : AtX o c i y z) :
    ¬(world A).edge (bv c (clock (2*i+1) (.guard g))) y := by
  cases h with
  | prior x hx => rw [seed_edge hx]; simp [sig,clockSig]
  | clk r v le hv free =>
    rw [same]
    simp only [edge,show 2*i+1 ≠ r by omega,show ¬2*i+1 < r by omega,if_false]
    cases v <;> simp [earlier,clockSig]
  | tok t =>
    rw [same]
    simp [W,edge,earlier,clockSig]
  | itm b u | tip b =>
    rw [same]
    simp [P,Z,edge,mixed,show 2*i+1 ≠ 2*slots A by omega]

theorem u_cross (_hi : i < slots A) (h : AtX o c i y z) :
    (world A).edge (bv c (U i)) y ↔ midJoin i reader z := by
  cases h with
  | prior x hx => rw [seed_edge hx]; rfl
  | clk r v le hv free => rw [same]; exact readU_clock le free
  | tok t => rw [same]; simp [edge,U,W,earlier,midJoin]
  | itm b u hu =>
    rw [same]
    have := (by decide : ∀ g ∈ itemRoles, g ≠ f1) u hu
    simp [U,Z,edge,mixed,show 2*i+1 ≠ 2*slots A by omega,demand,midJoin,this]
  | tip b => rw [same]; simp [U,P,Z,edge,mixed,demand,midJoin,clockSig]

theorem group_cross (hi : i < slots A) (ha : atPos o a = i+1) (g : Role) (h : AtX o c i y z) :
    (world A).edge (bv c (Z a g)) y ↔ midJoin i (itemShade a g) z := by
  cases h with
  | prior x hx => rw [seed_edge hx]; exact item_read ha _ _
  | clk r v le hv free =>
    rw [same,← item_read ha]
    exact old_mixed (by omega) hv _ _ _
  | tok t =>
    rw [same]
    have no : ∀ u, ¬midJoin i u (token t) := by
      intro u
      cases u <;> simp [midJoin]
    exact iff_of_false (by simp [Z,W,edge,mixed,show 2*i ≠ 2*slots A by omega]) (no _)
  | itm b u hu le free =>
    rw [same,← item_read ha]
    exact iff_of_false (path_old ha le u free) (item_item hu _ _)
  | tip b hb hl =>
    obtain ⟨eq,hk⟩ := path_prev ha hb hl
    rw [same]
    simp [Z,P,edge,eq,← hk]
    simp only [itemShade]
    split_ifs <;> simp [midJoin] <;> grind

theorem token_clock (hi : i < slots A) (hr : r ≤ 2*i) (hv : v ∈ clockGroup A r)
    (hh : (clockSig A r v).1 ∈ Role.h :: S (i+1)) (t) :
    edge A (W i t) (clock r v) := by
  obtain ⟨nd,hu,_⟩ := early_roles (by omega : r < 2*slots A) hv
  have he : v = .u := by
    apply hu.mp
    simp only [S] at hh
    split at hh <;> simpa [nd] using hh
  subst v
  rcases hr.eq_or_lt with rfl|lt
  · simp [W,edge]
  · simp [W,edge,ne_of_gt lt,not_lt_of_ge lt.le,earlier,clockSig]

theorem token_base (hi : i < slots A) (t) (h : AtX o c i y (base g))
    (hg : g ∈ Role.h :: S (i+1)) : (world A).edge (bv c (W i t)) y := by
  cases h with
  | prior x hx =>
    rw [seed_edge hx,readW]
    change role A y ∈ Role.h :: S (i+1) at hg
    simp at hg ⊢
    tauto
  | clk r v le hv _ =>
    rw [same]
    exact token_clock hi le hv hg t
  | itm b u hu =>
    exact (item_item hu (i+1) c1 hg).elim

theorem old_mid (hi : i < slots A) (hx : AtX o c i x z) (hy : AtX o c i y z')
    (rel : midJoin i z z') : (world A).edge x y := by
  cases hx with
  | tok t =>
    cases z' with
    | base g => exact token_base hi t hy rel
    | _ => simp [midJoin] at rel
  | prior | clk | itm | tip => simp [basic,midJoin] at rel

theorem item_mid (ha : atPos o a = i+1) {u g} (hu : u ∈ itemRoles) :
    ¬midJoin i (itemShade a g) (itemShade a u) := by
  have bare : ∀ z, z ≠ path → (∀ r, z = base r → r ∈ itemRoles) →
      ¬midJoin i (itemShade a g) z := by
    intro z np role'
    cases z with
    | base r =>
      rw [← item_read ha]
      exact item_item (role' r rfl) _ _
    | token t | fresh t | reader | path =>
      cases itemShade a g <;> simp_all [midJoin]
  apply bare
  · unfold itemShade; split_ifs <;> simp
  · intro r
    unfold itemShade
    split_ifs <;> intro eq <;> cases eq <;> exact hu

theorem new_mid (ha : atPos o a = i+1) (hx : Middle c i a x z) (hy : Middle c i a y z')
    (rel : midJoin i z z') : (world A).edge x y := by
  cases hx with
  | guard => simp [midJoin] at rel
  | read =>
    cases hy with
    | guard => rw [same]; simp [U,edge]
    | read => simp [midJoin] at rel
    | piece g hg =>
      have nf := (by decide : ∀ u ∈ itemRoles, u ≠ f1) g hg
      unfold itemShade at rel
      split_ifs at rel <;> simp [midJoin,nf] at rel <;> grind
  | piece g =>
    cases hy with
    | guard u hu => exact (item_guard hu _ _ ((item_read ha _ _).mpr rel)).elim
    | read => cases itemShade a g <;> simp [midJoin] at rel
    | piece u hu => exact (item_mid ha hu rel).elim

theorem reverse_mid (hx : AtX o c i x z) (hy : Middle c i a y z')
    (rel : midJoin i z z') : (world A).edge x y := by
  cases hx with
  | tok t =>
    cases hy with
    | guard g hg => exact (item_guard hg (i+1) c1 rel).elim
    | read => simp [midJoin] at rel
    | piece g hg =>
      unfold itemShade at rel
      split_ifs at rel <;> simp only [midJoin] at rel <;> try contradiction
      all_goals exact (item_item hg (i+1) c1 rel).elim
  | prior | clk | itm | tip => simp [basic,midJoin] at rel

theorem oldMidRelease (h : AtX o c i x z) : AtY o c i x (midRelease a z) := by
  cases h with
  | prior _ hx => exact .prior _ hx
  | clk r v le hv free => exact .clk r v (by omega) hv free (by omega)
  | tok t => exact .tok t
  | itm b u hu le _ => exact .itm b u hu (by omega) (by omega) (by omega)
  | tip b hb hl => exact .itm b b1 (by decide) (by omega) (by omega) (by omega)

theorem newMidRelease (ha : atPos o a = i+1) (h : Middle c i a x z) :
    AtY o c i x (midRelease a z) := by
  cases h with
  | guard u hu =>
    exact .clk _ _ le_rfl (List.mem_append_left _ (List.mem_map.mpr ⟨_,hu,rfl⟩))
      (by omega) (by simp)
  | read => exact .current
  | piece u hu =>
    by_cases h1 : u = c1
    · subst u; exact .dem a ha false
    by_cases h2 : u = c2
    · subst u; exact .dem a ha true
    by_cases h3 : u = b1
    · subst u
      change AtY o c i _ (if a.k < 14 * A.a a.j then path else base b1)
      split_ifs with hl
      · exact .tip a ha hl
      · exact .itm a b1 hu ha.le (fun _ h => (hl h).elim) (by simp [demand])
    have eq : midRelease a (itemShade a u) = base u := by
      simp only [itemShade,if_neg h1,if_neg h2,if_neg h3]
      split_ifs <;> simp [midRelease] <;> grind
    rw [eq]
    exact .itm a u hu ha.le (fun _ _ => h3) (by simp [demand,h1,h2])

theorem centerStep (hi : i < slots A) (ha : atPos o a = i+1) :
    Step A (AtX o c i) (Middle c i a) (AtY o c i) (midJoin i) (midRelease a) where
  cross := by
    intro x y z z' hx hy
    cases hx with
    | guard => exact iff_of_false (guard_cross hi hy) (by simp [midJoin])
    | read => exact u_cross hi hy
    | piece g => exact group_cross hi ha g hy
  oo := old_mid hi
  nn := new_mid ha
  on' := reverse_mid
  old := oldMidRelease
  new := newMidRelease ha

theorem center (hi : i < slots A) (h : Made A (doneX o c i) (AtX o c i)) :
    Made A (doneY o c i) (AtY o c i) := by
  obtain ⟨a,ha⟩ := o.cover i hi
  exact h.next (centerSmall c i a) midMark (centerDisj ha) (centerUnion ha) (centerStep hi ha)

end Lax334601Proofs.Upper
