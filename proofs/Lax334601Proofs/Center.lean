import Lax334601Proofs.Batches

namespace Lax334601Proofs.Upper
open Lax334601.ThreePartition Body Role Vertex Reduction Atom Build Chain
open Scene
open Shade
variable {A : Instance} {o : Order A} {a b : Piece A} {i j k r c : ℕ} {x y : Name}
attribute [local irreducible] Reduction.output
variable {g : Role} {v : Clock} {z : Shade}

theorem early_roles (hr : r < 2*slots A) (hv : v ∈ clockGroup A r) :
    (clockSig A r v).1 ≠ d ∧ ((clockSig A r v).1 = Role.h ↔ v = .u) ∧
    (v = .u → r % 2 = 1) := by
  have hn : r/2 ≠ slots A := by omega
  have he := ne_of_lt hr
  simp only [clockGroup,if_neg hn,List.mem_append,List.mem_map] at hv
  rcases hv with ⟨g,hg,rfl⟩|hv
  · have := (by decide : ∀ g ∈ guards, g ≠ d ∧ g ≠ Role.h) g hg
    simpa [clockSig] using this
  · have ok : ∀ w ∈ [Clock.q1,.q2,.q3,.q4,.x false,.x true,.y false,.y true,.w false,.w true,.e],
        (clockSig A r w).1 ≠ d ∧ ((clockSig A r w).1 = Role.h ↔ w = .u) ∧ (w = .u → r%2 = 1) := by
      simp [clockSig,C,he]
    split_ifs at hv with ho
    · simp only [List.mem_singleton] at hv
      subst v
      simp [clockSig,ho]
    all_goals
      apply ok
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil] at hv ⊢
      grind

theorem old_mixed (hr : r < 2*slots A) (hv : v ∈ clockGroup A r) (k) (g) (j) :
    edge A (item j k g) (clock r v) ↔ (clockSig A r v).1 ∈ itemRead k g := by
  obtain ⟨nd,hh,_⟩ := early_roles hr hv
  simp only [edge,mixed,ne_of_lt hr,false_and,or_false,demand,itemRead,S]
  split_ifs <;> simp [nd,hh] <;> grind

theorem readU_clock (hr : r ≤ 2*i) (free : r = 2*i → ∀ t, v ≠ Clock.w t) :
    edge A (U i) (clock r v) ↔ (clockSig A r v).1 ∈ [f1,c1,c2] := by
  simp only [U,edge,show 2*i+1 ≠ r by omega,show ¬2*i+1 < r by omega,if_false]
  cases v <;> try rfl
  rename_i t
  have : 2*i ≠ r := by intro eq; exact free (by omega) t rfl
  simp [earlier,this,clockSig]

theorem path_prev (ha : atPos o a = i+1) (hb : atPos o b = i) (hl : live b) :
    a.j = b.j ∧ b.k+1 = a.k := by
  let next : Piece A := ⟨b.j,b.k+1,b.hj,by omega,hl⟩
  have he : a = next := by
    apply o.unique
    change atPos o a = atPos o next
    unfold atPos at *
    simp only [next]
    omega
  have hj := congrArg Piece.j he
  have hk := congrArg Piece.k he
  exact ⟨hj,hk.symm⟩

theorem path_old (ha : atPos o a = i+1) (hb : atPos o b ≤ i)
    (u : Role) (free : atPos o b = i → live b → u ≠ b1) :
    ¬edge A (Z a g) (Z b u) := by
  rintro ⟨hj,h⟩
  have bound := a.bound
  unfold atPos at *
  rw [hj] at ha bound
  rcases h with ⟨eq,_⟩|⟨_,rfl,h⟩
  · omega
  · exact free (by omega) (by unfold live; omega) rfl

def itemShade (a : Piece A) (g : Role) : Shade :=
  if g = c1 then token false else if g = c2 then token true else
  if g = b1 then fresh false else
  if g = (if a.k % 2 = 1 then b2 else b3) then fresh true else base g

inductive Middle (c i : ℕ) (a : Piece A) : Marks
  | guard (g : Role) (hg : g ∈ guards) : Middle c i a (bv c (clock (2*i+1) (.guard g))) (base g)
  | read : Middle c i a (bv c (U i)) reader
  | piece (g : Role) (hg : g ∈ itemRoles) : Middle c i a (bv c (Z a g)) (itemShade a g)

def midJoin (i : ℕ) : Shade → Shade → Prop
  | reader,base g => g ∈ [f1,c1,c2]
  | token _,base g => g ∈ Role.h :: S (i+1)
  | fresh _,base g => g = d
  | fresh false,path => True
  | _,_ => False

def midRelease (a : Piece A) : Shade → Shade
  | path => base b1
  | fresh false => if a.k < 14*A.a a.j then path else base b1
  | fresh true => base (if a.k % 2 = 1 then b2 else b3)
  | z => z

theorem item_read (ha : atPos o a = i+1) (g u) :
    u ∈ itemRead a.k g ↔ midJoin i (itemShade a g) (base u) := by
  simp only [itemShade,itemRead,S,parity ha]
  split_ifs <;> simp [midJoin,S] <;> grind

theorem item_guard {g} (hg : g ∈ guards) (k u) : g ∉ itemRead k u := by
  have := (by decide : ∀ g ∈ guards, g ≠ Role.h ∧ g ≠ d) g hg
  simp only [itemRead,S]
  split_ifs <;> simp [this.1,this.2]

theorem item_item {g} (hg : g ∈ itemRoles) (k u) : g ∉ itemRead k u := by
  have := (by decide : ∀ g ∈ itemRoles, g ≠ Role.h ∧ g ≠ d) g hg
  simp only [itemRead,S]
  split_ifs <;> simp [this.1,this.2]

theorem midMark (x : Name) (hx : centerBatch c i a x) : ∃ z, Middle c i a x z := by
  rcases hx with ⟨v,hv,rfl⟩|⟨g,hg,rfl⟩
  · simp only [clockGroup,show (2*i+1)%2=1 by omega,if_true,List.mem_append,List.mem_map,
      List.mem_singleton] at hv
    rcases hv with ⟨g,hg,rfl⟩|rfl
    · exact ⟨_,.guard g hg⟩
    · exact ⟨_,.read⟩
  · exact ⟨_,.piece g hg⟩

end Lax334601Proofs.Upper
