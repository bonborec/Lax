import Lax334601Proofs.Batches

namespace Lax334601Proofs.Upper
open Lax334601.ThreePartition Body Role Vertex Reduction Atom Build Chain
open Scene
open Shade
variable {A : Instance} {o : Order A} {a b : Piece A} {i j k r c : ℕ} {x y : Name}
attribute [local irreducible] Reduction.output

theorem addDummies (h : Can (world A) (beforeCopy A c) (basic A)) :
    Made A (seed A c) (plain A (seed A c)) := by
  let t (x : Name) := ∃ g, x = (c,dummy g)
  have small : Can (world A) t (basic A) := by
    refine Can.small (roles.map fun g => (c,dummy g)) (by rw [List.length_map]; decide) ?_
    rintro _ ⟨g,rfl⟩
    exact List.mem_map.mpr ⟨g,role_in g,rfl⟩
  apply plain_iff.mpr
  refine h.attach (b := basic A) small ?_ (fun _ _ _ _ e => e) code code_inj
    (fun _ _ => False) ?_ (by simp) (by simp) (by simp) id (fun _ => Iff.rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro _ ⟨lt,_⟩ ⟨g,rfl⟩
    exact (Nat.lt_irrefl _ lt)
  · rintro _ y ⟨g,rfl⟩ ⟨lt,_⟩
    change adjacent A _ _ ↔ _
    simp [adjacent,across,signature,ne_of_gt lt,not_lt_of_ge lt.le]

def startShade : Clock → Shade
  | .q1 => reader
  | .q2 => path
  | .q3 => fresh false
  | .q4 => fresh true
  | .w t => token t
  | .guard g => base g
  | _ => base b1

def startMark (A : Instance) (c : ℕ) : Marks :=
  fun x z => ∃ v ∈ clockGroup A 0, x = bv c (clock 0 v) ∧ z = startShade v

def startJoin : Shade → Shade → Prop
  | reader,base g => g = c1
  | path,base g => g = c2
  | fresh false,base g => g = c1 ∨ g = c2
  | fresh true,base g => g = d
  | token t,base g => g = Role.h ∨ g = (if t then f3 else f2)
  | _,_ => False

def startRelease : Shade → Shade
  | base g => base g
  | token t => token t
  | _ => base f1

theorem initialClock (A : Instance) :
    clockGroup A 0 = guards.map Clock.guard ++ [.q1,.q2,.q3,.q4,.w false,.w true] := by
  simp [clockGroup,ne_of_lt (slots_pos A)]

theorem startRead {v} (hv : v ∈ clockGroup A 0) (g : Role) :
    g ∈ (clockSig A 0 v).2 ↔ startJoin (startShade v) (base g) := by
  rw [initialClock] at hv
  simp only [List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with ⟨z,_,rfl⟩|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [startJoin,startShade,clockSig,S]

theorem startIrrefl (z : Shade) : ¬startJoin z z := by
  cases z <;> simp [startJoin]

theorem initialStep (o : Order A) (c : ℕ) :
    Step A (plain A (seed A c)) (startMark A c) (AtX o c 0) startJoin startRelease where
  cross := by
    rintro _ y _ _ ⟨v,hv,rfl,rfl⟩ ⟨hy,rfl⟩
    rw [seed_edge hy]
    exact startRead hv _
  oo := by
    rintro x y _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
    simp [basic,startJoin]
  nn := by
    rintro _ _ _ _ ⟨v,_,rfl,rfl⟩ ⟨w,_,rfl,rfl⟩ he
    rw [same]
    simp only [edge,if_true]
    rintro rfl
    exact startIrrefl _ he
  on' := by
    rintro x y _ _ ⟨_,rfl⟩ _
    simp [basic,startJoin]
  old := by
    rintro x _ ⟨hx,rfl⟩
    exact AtX.prior x hx
  new := by
    rintro _ _ ⟨v,hv,rfl,rfl⟩
    have mem := hv
    rw [initialClock] at hv
    simp only [List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with ⟨z,_,rfl⟩|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .clk 0 _ le_rfl mem (by simp)
    · exact .clk 0 _ le_rfl mem (by simp)
    · exact .clk 0 _ le_rfl mem (by simp)
    · exact .clk 0 _ le_rfl mem (by simp)
    · exact .clk 0 _ le_rfl mem (by simp)
    · exact .tok false (slots_pos A)
    · exact .tok true (slots_pos A)

theorem initial (o : Order A) (h : Can (world A) (beforeCopy A c) (basic A)) :
    Made A (doneX o c 0) (AtX o c 0) := by
  refine (addDummies h).next (clockSmall A c 0) ?_ ?_ ?_ (initialStep o c)
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,v,hv,rfl,rfl⟩
  · rintro x hx ⟨v,_,rfl⟩
    exact seed_ne hx _ rfl
  · intro x
    constructor
    · rintro (hx|⟨j,le,hj⟩|⟨b,le,_⟩)
      · exact .inl hx
      · obtain rfl : j = 0 := by omega
        exact .inr hj
      · exact (not_le_of_gt (pos_bounds o b).1 le).elim
    · rintro (hx|hx)
      · exact .inl hx
      · exact .inr (.inl ⟨0,le_rfl,hx⟩)

end Lax334601Proofs.Upper
