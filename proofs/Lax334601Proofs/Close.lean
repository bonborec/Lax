import Lax334601Proofs.Center

namespace Lax334601Proofs.Upper
open Lax334601.ThreePartition Body Role Vertex Reduction Atom Build Chain
open Scene
open Shade
variable {A : Instance} {o : Order A} {a b : Piece A} {i j k r c : ℕ} {x y : Name}
attribute [local irreducible] Reduction.output
variable {g : Role} {v : Clock} {z z' : Shade}

/-- The path color is available for e precisely when we need it. -/
def closeShade : Clock → Shade
  | .guard g => base g
  | .x t => token t
  | .y t => base (C t)
  | .w t => fresh t
  | .h1 => fresh false
  | .h2 => fresh true
  | .e => path
  | _ => reader

def Close (A : Instance) (c i : ℕ) : Marks :=
  fun x z => ∃ v ∈ clockGroup A (2*(i+1)), x = bv c (clock (2*(i+1)) v) ∧ z = closeShade v

def closeRead (A : Instance) (i : ℕ) : Shade → List Role
  | token _ => if i+1 = slots A then [d] else [Role.h]
  | fresh t => if i+1 = slots A then (if t then [c2,b3,b4] else [c1,b2])
      else [Role.h,if t then f3 else f2] ++ S (i+1+1)
  | path => if width A ∣ i+1 then (if i+1 = slots A then [f1] else [d]) else []
  | _ => []

def closeJoin (A : Instance) (i : ℕ) (z : Shade) : Shade → Prop
  | base g => g ∈ closeRead A i z
  | token t => C t ∈ closeRead A i z
  | reader => match z with
    | base g => demand g
    | fresh _ => i+1 ≠ slots A
    | _ => False
  | _ => False

def closeRelease (A : Instance) (i : ℕ) : Shade → Shade
  | base g => base g
  | token t => base (C t)
  | reader => base Role.h
  | path => if width A ∣ i+1 then (if i+1 = slots A then base d else base c1) else path
  | fresh t => if i+1 = slots A then base Role.h else token t

def groupEnd (A : Instance) (i : ℕ) : List Clock :=
  if i+1 = slots A then [.guard Role.h,.h1,.h2,.e]
  else [.w false,.w true] ++ (if width A ∣ i+1 then [.e] else [])

theorem closeGroup (A : Instance) (i) :
    clockGroup A (2*(i+1)) = guards.map Clock.guard ++
      ([.x false,.x true,.y false,.y true] ++ groupEnd A i) := by
  by_cases dv : width A ∣ i+1
  · have hd : 14*A.b ∣ i+1 := dv
    simp [clockGroup,groupEnd,dv,hd]
  · have hd : ¬14*A.b ∣ i+1 := dv
    simp [clockGroup,groupEnd,dv,hd]

theorem closeCases (hv : v ∈ clockGroup A (2*(i+1))) :
    (∃ g ∈ guards, v = .guard g) ∨ (∃ t, v = .x t) ∨ (∃ t, v = .y t) ∨
    ((∃ t, v = .w t) ∧ i+1 ≠ slots A) ∨
    ((v = .guard Role.h ∨ v = .h1 ∨ v = .h2) ∧ i+1 = slots A) ∨
    (v = .e ∧ width A ∣ i+1) := by
  rw [closeGroup] at hv
  simp only [List.mem_append,List.mem_map] at hv
  rcases hv with ⟨g,hg,rfl⟩|h|h
  · exact .inl ⟨_,hg,rfl⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact .inr (.inl ⟨_,rfl⟩)
    · exact .inr (.inl ⟨_,rfl⟩)
    · exact .inr (.inr (.inl ⟨_,rfl⟩))
    · exact .inr (.inr (.inl ⟨_,rfl⟩))
  · unfold groupEnd at h
    split_ifs at h with he hd
    · have dv : width A ∣ i+1 := he.symm ▸ last_cut A
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      grind
    · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with (rfl|rfl)|rfl
      · exact .inr (.inr (.inr (.inl ⟨⟨_,rfl⟩,he⟩)))
      · exact .inr (.inr (.inr (.inl ⟨⟨_,rfl⟩,he⟩)))
      · exact .inr (.inr (.inr (.inr (.inr ⟨rfl,hd⟩))))
    · simp only [List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> exact .inr (.inr (.inr (.inl ⟨⟨_,rfl⟩,he⟩)))

theorem closeRead_spec (hv : v ∈ clockGroup A (2*(i+1))) :
    closeRead A i (closeShade v) = (clockSig A (2*(i+1)) v).2 := by
  rcases closeCases hv with ⟨g,_,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨⟨t,rfl⟩,hne⟩|⟨rfl|rfl|rfl,he⟩|⟨rfl,hd⟩
  all_goals simp [closeRead,closeShade,clockSig,show (2*(i+1) = 2*slots A) ↔ i+1 = slots A by omega,
    *] <;> split <;> rfl

theorem closeItem (hv : v ∈ clockGroup A (2*(i+1))) (hg : g ∈ itemRoles) (j k) :
    edge A (clock (2*(i+1)) v) (item j k g) ↔
      g ∈ (clockSig A (2*(i+1)) v).2 := by
  have ne : g ≠ Role.h ∧ g ≠ d ∧ g ≠ f2 ∧ g ≠ f3 :=
    (by decide : ∀ u ∈ itemRoles, u ≠ Role.h ∧ u ≠ d ∧ u ≠ f2 ∧ u ≠ f3) g hg
  have hn : v ≠ Clock.u := by
    intro eq
    subst v
    rw [closeGroup] at hv
    unfold groupEnd at hv
    split_ifs at hv <;> simp at hv
  simp only [edge,mixed,hn,false_and,false_or,
    show (2*(i+1) = 2*slots A) ↔ i+1 = slots A by omega]
  by_cases h : i+1 = slots A
  · simp [h]
  · have no : g ∉ (clockSig A (2*(i+1)) v).2 := by
      rw [← closeRead_spec hv]
      have any (s : Shade) : g ∉ closeRead A i s := by
        cases s <;> simp only [closeRead,S,if_neg h] <;> (try split_ifs) <;>
          simp [ne.1,ne.2.1,ne.2.2.1,ne.2.2.2]
      exact any _
    simp [no]

theorem closeClock (hr : r ≤ 2*i+1) (old : r = 2*i+1 → v ≠ Clock.u)
    {w} (hw : w ∈ clockGroup A (2*(i+1))) :
    edge A (clock (2*(i+1)) w) (clock r v) ↔
      (clockSig A r v).1 ∈ (clockSig A (2*(i+1)) w).2 := by
  simp only [edge,show 2*(i+1) ≠ r by omega,show ¬2*(i+1) < r by omega,if_false]
  have hn : w ≠ Clock.u := by
    rintro rfl
    rw [closeGroup] at hw
    unfold groupEnd at hw
    split_ifs at hw <;> simp at hw
  cases v <;> cases w <;> try rfl
  all_goals try contradiction
  all_goals
    have ne : 2*(i+1) ≠ r+1 := by intro eq; exact old (by omega) rfl
    simp [earlier,ne,clockSig,C]

theorem closeU (hv : v ∈ clockGroup A (2*(i+1))) :
    edge A (clock (2*(i+1)) v) (U i) ↔ closeJoin A i (closeShade v) reader := by
  simp only [U,edge,show 2*(i+1) ≠ 2*i+1 by omega,show ¬2*(i+1) < 2*i+1 by omega,if_false]
  rcases closeCases hv with ⟨g,hg,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨⟨t,rfl⟩,hne⟩|⟨rfl|rfl|rfl,he⟩|⟨rfl,hd⟩
  · have nd : ¬demand g := (by unfold demand; decide : ∀ u ∈ guards, ¬demand u) g hg
    simp [earlier,clockSig,closeJoin,closeShade,nd]
  all_goals simp [earlier,clockSig,closeJoin,closeShade,demand,C,
    show 2*(i+1) = 2*i+1+1 by omega, *] <;> split_ifs <;> simp

theorem closeCross (hx : Close A c i x z) (hy : AtY o c i y z') :
    (world A).edge x y ↔ closeJoin A i z z' := by
  obtain ⟨v,hv,rfl,rfl⟩ := hx
  have read := closeRead_spec hv
  cases hy with
  | prior p hp =>
    rw [seed_edge hp]
    simp only [basic,closeJoin,read,sig]
  | clk r w le hw free old =>
    rw [same,closeClock le old hv]
    simp only [closeJoin,read]
  | tok t =>
    rw [same]
    unfold W
    rw [closeClock (by omega) (by simp) hv]
    simp only [closeJoin,read,clockSig]
  | current => rw [same]; exact closeU hv
  | itm b g hg =>
    rw [same,Z,closeItem hv hg]
    simp only [closeJoin,read]
  | dem b _ t =>
    rw [same,D,Z,closeItem hv (by cases t <;> decide)]
    simp only [closeJoin,read]
  | tip b =>
    rw [same,P,Z,closeItem hv (by decide)]
    exact iff_of_false (noB1 (clock (2*(i+1)) v)) (by simp [closeJoin])

theorem oldCloseRelease (hi : i < slots A) (hx : AtY o c i x z) :
    AtX o c (i+1) x (closeRelease A i z) := by
  cases hx with
  | prior _ hx => exact .prior _ hx
  | clk r v le hv => exact .clk r _ (by omega) hv (by omega)
  | tok t =>
    exact .clk _ _ (by omega) (mem_clock.mp (memW hi t)).2 (by omega)
  | current =>
    exact .clk _ _ (by omega) (mem_clock.mp (memU hi)).2 (by omega)
  | itm b g hg le free => exact .itm b g hg le free
  | dem b hb t =>
    exact .itm b _ (by cases t <;> decide) hb.le (by cases t <;> simp [C])
  | tip b hb hl =>
    simp only [closeRelease,if_neg (cut_live hb hl)]
    exact .tip b hb hl

theorem newCloseRelease (hi : i < slots A) (hx : Close A c i x z) :
    AtX o c (i+1) x (closeRelease A i z) := by
  obtain ⟨v,hv,rfl,rfl⟩ := hx
  rcases closeCases hv with ⟨g,_,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩|⟨⟨t,rfl⟩,hne⟩|⟨rfl|rfl|rfl,he⟩|⟨rfl,hd⟩
  · exact .clk _ _ le_rfl hv (by simp)
  · exact .clk _ _ le_rfl hv (by simp)
  · exact .clk _ _ le_rfl hv (by simp)
  · simp only [closeRelease,closeShade,if_neg hne]
    exact .tok _ (by omega)
  · exact .clk _ _ le_rfl hv (by simp)
  · simp only [closeRelease,closeShade,if_pos he]
    exact .clk _ _ le_rfl hv (by simp)
  · simp only [closeRelease,closeShade,if_pos he]
    exact .clk _ _ le_rfl hv (by simp)
  · have eq : closeRelease A i (closeShade .e) = base (clockSig A (2*(i+1)) .e).1 := by
      simp only [closeRelease,closeShade,if_pos hd,clockSig,
        show (2*(i+1) = 2*slots A) ↔ i+1 = slots A by omega]
      split <;> rfl
    rw [eq]
    exact .clk _ _ le_rfl hv (by simp)

end Lax334601Proofs.Upper
