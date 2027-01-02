import Lax715214Proofs.BandCycle

namespace Lax715214Proofs.Band

variable {N : ℕ}

def railNo (r : Rail N) : ℕ :=
  if r.2 then 2*N-1-r.1.val else r.1.val

theorem railNo_lt (r : Rail N) : railNo r < 2*N := by unfold railNo; split <;> omega

def byNo (k : Fin (2*N)) : Rail N :=
  if h : k.val < N then (⟨k.val,h⟩,false) else (⟨2*N-1-k.val,by omega⟩,true)

@[simp] theorem railNo_byNo (k : Fin (2*N)) : railNo (byNo k) = k.val := by
  unfold byNo
  split <;> simp only [railNo,Bool.false_eq_true,if_false,if_true]
  omega

@[simp] theorem byNo_railNo (r : Rail N) : byNo ⟨railNo r,railNo_lt _⟩ = r := by
  rcases r with ⟨c,_|_⟩
  · simp [railNo,byNo]
  · have h : ¬2*N-1-c.val < N := by omega
    simp [railNo,byNo,h,← Fin.val_inj]
    omega

theorem railNo_inj : Function.Injective (railNo (N := N)) := by
  intro r s e
  exact (byNo_railNo r).symm.trans ((congrArg byNo (Fin.ext e)).trans (byNo_railNo s))

def groupAt (r : Rail N) (k : ℕ) : Group N := ↑(railNo r * 12000 + k)

theorem groupAt_val (r : Rail N) {k : ℕ} (h : k < 12000) :
    (groupAt r k).val = railNo r * 12000 + k :=
  ZMod.val_natCast_of_lt (by have := railNo_lt r; omega)

variable [NeZero N]
def groupRail (g : Group N) : Rail N := byNo ⟨g.val/12000,by have := g.val_lt; omega⟩

@[simp] theorem railNo_groupRail (g : Group N) : railNo (groupRail g) = g.val/12000 :=
  railNo_byNo _

theorem groupRail_at (r : Rail N) {k : ℕ} (h : k < 12000) :
    groupRail (groupAt r k) = r := by
  apply railNo_inj
  rw [railNo_groupRail,groupAt_val r h]
  omega

@[simp] theorem groupAt_rail (g : Group N) : groupAt (groupRail g) (g.val%12000) = g := by
  apply ZMod.val_injective
  rw [groupAt_val _ (by omega),railNo_groupRail]
  omega

omit [NeZero N] in
theorem groupAt_inj {r s : Rail N} {i j : ℕ} (hi : i < 12000) (hj : j < 12000)
    (e : groupAt r i = groupAt s j) : r = s ∧ i = j := by
  have eq := congrArg ZMod.val e
  rw [groupAt_val _ hi,groupAt_val _ hj] at eq
  exact ⟨railNo_inj (by omega),by omega⟩

def seedGroup (N : ℕ) (b : Bool) : Group N := ↑(N*12000-1+b.toNat)
def SeedGroup (g : Group N) := ∃ b, g = seedGroup N b

theorem seed_val (b : Bool) : (seedGroup N b).val = N*12000-1+b.toNat :=
  ZMod.val_natCast_of_lt (by have := NeZero.ne N; cases b <;> simp <;> omega)

omit [NeZero N] in
theorem seed_succ : seedGroup N false + 1 = seedGroup N true := by
  simp [seedGroup]

omit [NeZero N] in
theorem seeds_adj : successive (seedGroup N false) (seedGroup N true) := .inl seed_succ

theorem seed_inj : Function.Injective (seedGroup N) := by
  intro a b e
  have := congrArg ZMod.val e
  rw [seed_val,seed_val] at this
  cases a <;> cases b <;> simp_all

theorem seed_last {g : Group N} (s : SeedGroup g) : (groupRail g).1.val+1 = N := by
  obtain ⟨b,rfl⟩ := s
  have h := railNo_groupRail (seedGroup N b)
  rw [seed_val,railNo] at h
  have := NeZero.ne N
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] at h ⊢ <;> split at h <;> omega

theorem seed_edge {g : Group N} (s : SeedGroup g) : g.val%12000 = 11999 ∨ g.val%12000 = 0 := by
  obtain ⟨b,rfl⟩ := s
  rw [seed_val]
  have := NeZero.ne N
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem close_rail {g h : Group N} (e : h ∈ five g) :
    Nat.dist (railNo (groupRail g)) (railNo (groupRail h)) ≤ 1 ∨
      2*N ≤ Nat.dist (railNo (groupRail g)) (railNo (groupRail h)) + 1 := by
  have := close_val e
  simp only [railNo_groupRail,Nat.dist] at *
  omega

omit [NeZero N] in
theorem rail_cases {a b : Rail N}
    (h : Nat.dist (railNo a) (railNo b) ≤ 1 ∨ 2*N ≤ Nat.dist (railNo a) (railNo b) + 1) :
    a.2 = b.2 ∧ Nat.dist a.1.val b.1.val ≤ 1 ∨
    a.1.val = 0 ∧ b.1.val = 0 ∨ a.1.val+1 = N ∧ b.1.val+1 = N := by
  rcases a with ⟨x,_|_⟩ <;> rcases b with ⟨y,_|_⟩ <;>
    simp only [Nat.dist,railNo,Bool.false_eq_true,if_false,if_true,reduceCtorEq,true_and,false_and] at * <;> omega

theorem close_cell {g h : Group N} (e : h ∈ five g) :
    Nat.dist (groupRail g).1.val (groupRail h).1.val ≤ 1 := by
  have := rail_cases (close_rail e)
  simp only [Nat.dist] at *
  omega

theorem close_place (D : Spec N) {g h : Group N} (e : h ∈ five g) :
    Nat.dist (place D.cols (groupRail g)) (place D.cols (groupRail h)) ≤ 2 := by
  rcases rail_cases (close_rail e) with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact align_step D _ _ a b
  · rw [align_start D _ _ a b,Nat.dist_self]; decide
  · rw [align_end D _ _ a b,Nat.dist_self]; decide

end Lax715214Proofs.Band
