import Lax334601Proofs.Sync

namespace Lax334601Proofs.Scene
open Lax334601.ThreePartition Body Role Vertex
variable {A : Instance} {s : Scene A} {t : ℕ} {x y z : Vertex}

noncomputable section
/-- Position i lies between X_i and X_(i+1). -/
def T (s : Scene A) (i : ℕ) := s.tick (2*i)
def V (s : Scene A) (i : ℕ) := s.tick (2*i+1)
end

variable {i r : ℕ}

theorem memG (hr : r ≤ 2*slots A) {g} (hg : g ∈ guards) :
    clock r (.guard g) ∈ vertices A := by
  apply guard_mem hr
  unfold guardRoles
  split <;> simp [hg]

theorem tw (s : Scene A) (hi : i < slots A) (b) : s.time (W i b) = s.T i :=
  sync s (memW hi b)
theorem tx (s : Scene A) (hi : i < slots A) (b) : s.time (X i b) = s.T (i+1) :=
  sync s (memX hi b)
theorem ty (s : Scene A) (hi : i < slots A) (b) : s.time (Y i b) = s.T (i+1) :=
  sync s (memY hi b)
theorem tu (s : Scene A) (hi : i < slots A) : s.time (U i) = s.V i :=
  sync s (memU hi)
theorem te (s : Scene A) (hi : i < slots A) (hb : 14*A.b ∣ i+1) :
    s.time (E i) = s.T (i+1) := sync s (memE hi hb)
theorem th (s : Scene A) (b) : s.time (H A b) = s.T (slots A) := sync s (memH A b)
theorem th₀ (s : Scene A) : s.time (H₀ A) = s.T (slots A) := sync s (memH₀ A)

theorem oldU (hi : i < slots A) (h : s.V i < s.T (i+1)) :
    s.Extra (s.T (i+1)) (U i) := by
  have lt := (s.tu hi).trans_lt h
  exact old_extra ⟨memU hi,lt.le⟩ ⟨memY hi false,(s.ty hi false).le⟩ lt (s.ty hi false)
    (seesY A i false) (by simp [Y,sig,clockSig])

def initialList := [W 0 false,W 0 true,clock 0 .q1,clock 0 .q2,clock 0 .q3,clock 0 .q4]

def core (A : Instance) (i : ℕ) :=
  [X i false,X i true] ++
    if i+1 = slots A then [H A false,H A true] else [W (i+1) false,W (i+1) true]

def ClosedRole (g : Role) := g = c1 ∨ g = c2 ∨ g = Role.h ∨ g = f1 ∨ g = d

theorem initial_bill (s : Scene A) : s.Bill (s.T 0) initialList := by
  apply Bill.arrive
  · have aux (v : Clock) (hm : clock 0 v ∈ vertices A) (hn : (clockSig A 0 v).2 ≠ []) :
        clock 0 v ∈ vertices A ∧ s.time (clock 0 v) = s.T 0 ∧ (sig A (clock 0 v)).2 ≠ [] :=
      ⟨hm,s.sync hm,hn⟩
    simp only [initialList,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      and_true,W]
    refine ⟨aux _ (memW (slots_pos A) _) ?_,aux _ (memW (slots_pos A) _) ?_,
      aux _ ?_ ?_,aux _ ?_ ?_,aux _ ?_ ?_,aux _ ?_ ?_⟩ <;> simp [mem_clock,clockGroup,clockSig]
  · simp only [initialList,List.map_cons,List.map_nil,key,W,C,S,sig,clockSig]
    decide

theorem core_spec (s : Scene A) (hi : i < slots A) {v} (hv : v ∈ core A i) :
    v ∈ vertices A ∧ s.time v = s.T (i+1) ∧ (sig A v).2 ≠ [] ∧
    ClosedRole (sig A v).1 ∧ ( (sig A v).1 = Role.h → b2 ∈ (sig A v).2 ∨ b3 ∈ (sig A v).2 ) := by
  simp only [core,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with (rfl|rfl)|hv
  · exact ⟨memX hi _,s.tx hi _,by rw [readX]; split <;> simp [C,ClosedRole]⟩
  · exact ⟨memX hi _,s.tx hi _,by rw [readX]; split <;> simp [C,ClosedRole]⟩
  split at hv
  next eq =>
    rw [eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl <;> exact ⟨memH A _,s.th _,by simp [H,sig,clockSig,ClosedRole]⟩
  next ne =>
    have lt : i+1 < slots A := by omega
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl <;> exact ⟨memW lt _,s.tw lt _,by simp [readW,ClosedRole,C]⟩

theorem core_key (A : Instance) (i) : ((core A i).map (key A)).Nodup := by
  unfold core
  split <;> simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,key,readX,readW]
  · simp only [H,sig,clockSig,C,Bool.false_eq_true,if_false,if_true]
    split_ifs; decide
  · simp only [S,C,Bool.false_eq_true,if_false,if_true]
    split_ifs <;> decide

theorem core_bill (s : Scene A) (hi : i < slots A) : s.Bill (s.T (i+1)) (core A i) := by
  apply Bill.arrive _ (core_key A i)
  intro v hv
  obtain ⟨a,b,c,_⟩ := s.core_spec hi hv
  exact ⟨a,b,c⟩

theorem core_len (A : Instance) (i : ℕ) : (core A i).length = 4 := by
  unfold core
  split <;> rfl

theorem late_guard (hi : i < slots A) (hv : s.T (i+1) ≤ s.V i) :
    s.Extra (s.T (i+1)) (clock (2*(i+1)) (.guard f1)) := by
  have hm := memG (A := A) (r := 2*(i+1)) (by omega) (g := f1) (by decide)
  have he : s.time (clock (2*(i+1)) (.guard f1)) = s.T (i+1) := s.sync hm
  refine Extra.back (test_extra ⟨memU hi,(s.tu hi).le⟩ (s.tu hi) ⟨hm,he.trans_le hv⟩
    (by simp [sig,clockSig,U]) ?_) he.le hv
  simp [U,edge,earlier,clockSig,show 2*(i+1) ≠ 2*i+1 by omega,show ¬2*(i+1)<2*i+1 by omega]

theorem close_fifth (s : Scene A) (hi : i < slots A) :
    ∃ z, s.Bill (s.T (i+1)) (z :: core A i) ∧ ((sig A z).1 = Role.h ∨ (sig A z).1 = f1) := by
  have bc := s.core_bill hi
  rcases lt_or_ge (s.V i) (s.T (i+1)) with hv|hv
  · have hu := oldU hi hv
    refine ⟨U i,bc.add hu ?_,Or.inl rfl⟩
    intro v hmem eq
    obtain ⟨hm,he,_,_,cond⟩ := s.core_spec hi hmem
    have same := role_eq ⟨hm,he.le⟩ hu.1 eq.symm
    rcases cond same with hb|hb
    · exact read_ne ⟨hm,he.le⟩ he hu.1 hb (by simp [U,sig,clockSig]) eq.symm
    · exact read_ne ⟨hm,he.le⟩ he hu.1 hb (by simp [U,sig,clockSig]) eq.symm
  · refine ⟨_,bc.diff_role (late_guard hi hv) ?_,Or.inr rfl⟩
    intro v hmem
    simp only [core,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hmem
    split at hmem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem <;>
      rcases hmem with (rfl|rfl)|(rfl|rfl) <;> simp [sig,clockSig,H,W,X,C]

theorem pad_diff (hi : i < slots A) (hb : 14*A.b ∣ i+1)
    (s : Scene A) {v} (hv : v ∈ core A i) :
    s.col (s.T (i+1)) (E i) ≠ s.col (s.T (i+1)) v := by
  intro eq
  obtain ⟨hm,he,_⟩ := s.core_spec hi hv
  have hk := eq_key ⟨memE hi hb,(s.te hi hb).le⟩ (s.te hi hb) ⟨hm,he.le⟩ he eq
  have hn : key A (E i) ∉ (core A i).map (key A) := by
    unfold core
    split <;> rename_i h <;> simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      key,readE,readX,readW,h,if_true,if_false]
    · simp [H,sig,clockSig,C]
    · simp [C,S]
      split <;> decide
  exact hn (List.mem_map.mpr ⟨v,hv,hk.symm⟩)

theorem close_count (s : Scene A) (hi : i < slots A) :
    ∃ l, s.Bill (s.T (i+1)) l ∧ (∀ x ∈ l, ClosedRole (sig A x).1) ∧
      5 ≤ l.length ∧ (14*A.b ∣ i+1 → 6 ≤ l.length) := by
  obtain ⟨z,bz,hz⟩ := s.close_fifth hi
  have hr : ∀ x ∈ z :: core A i, ClosedRole (sig A x).1 := by
    exact List.forall_mem_cons.mpr ⟨by unfold ClosedRole; tauto,fun v hv => (s.core_spec hi hv).2.2.2.1⟩
  by_cases hb : 14*A.b ∣ i+1
  · have he := arrive_extra (memE hi hb) (s.te hi hb) (by rw [readE]; split <;> decide)
    have eh : (sig A (E i)).1 = d ∨ (sig A (E i)).1 = c1 := by rw [readE]; split <;> decide
    have ex := bz.add he (List.forall_mem_cons.mpr
      ⟨fun eq => by have := role_eq he.1 (bz.extra z (by simp)).1 eq; grind,
       fun v hv => pad_diff hi hb s hv⟩)
    exact ⟨_,ex,List.forall_mem_cons.mpr ⟨by unfold ClosedRole; tauto,hr⟩,by simp [core_len]⟩
  · exact ⟨_,bz,hr,by simp [core_len,hb]⟩

theorem count (s : Scene A) (hi : i ≤ slots A) :
    ∃ l, s.Bill (s.T i) l ∧ (∀ x ∈ l, ClosedRole (sig A x).1) ∧ 5 ≤ l.length := by
  cases i with
  | zero =>
    exact ⟨_,s.initial_bill,by simp [initialList,ClosedRole,W,sig,clockSig,C],by decide⟩
  | succ i =>
    obtain ⟨l,hb,hr,hl,_⟩ := s.close_count hi
    exact ⟨l,hb,hr,hl⟩

theorem exclude_two (hi : i ≤ slots A) (hx : s.Extra (s.T i) x) (hy : s.Extra (s.T i) y)
    (nx : ¬ ClosedRole (sig A x).1) (ny : ¬ ClosedRole (sig A y).1)
    (ne : (sig A x).1 ≠ (sig A y).1) : False := by
  obtain ⟨l,hb,hr,hl⟩ := s.count hi
  have bx := hb.diff_role hx (fun z hz e => nx (e.symm ▸ hr z hz))
  have by' := bx.diff_role hy (List.forall_mem_cons.mpr
    ⟨ne.symm,fun z hz e => ny (e.symm ▸ hr z hz)⟩)
  have := by'.limit
  simp only [List.length_cons] at this
  omega

theorem boundary (hi : i < slots A) (hb : 14*A.b ∣ i+1) (hx : s.Extra (s.T (i+1)) x)
    (hp : (sig A x).1 = b1) : False := by
  obtain ⟨l,bl,hr,_,hl⟩ := s.close_count hi
  have hx' := bl.diff_role hx (fun z hz eq => by
    have := hr z hz
    rw [← eq,hp] at this
    simp [ClosedRole] at this)
  have := hx'.limit
  specialize hl hb
  simp only [List.length_cons] at this
  omega

theorem order (s : Scene A) (hi : i < slots A) (lo : 2*i < r) (up : r ≤ 2*slots A) :
    s.T i < s.tick r := by
  by_contra! h
  have he (b : Bool) : s.Extra (s.T i) (clock r (.guard (if b then f3 else f2))) := by
    have hm := memG up (g := if b then f3 else f2) (by cases b <;> decide)
    apply test_extra ⟨memW hi b,(s.tw hi b).le⟩ (s.tw hi b)
      ⟨hm,(s.sync hm).trans_le h⟩
    · simp [readW,show sig A (clock r (.guard (if b then f3 else f2))) =
        (if b then f3 else f2,[]) by rfl]
    · simp [W,edge,earlier,ne_of_gt lo,not_lt.mpr lo.le,clockSig]
  exact exclude_two hi.le (he false) (he true) (by simp [ClosedRole,sig,clockSig])
    (by simp [ClosedRole,sig,clockSig]) (by simp [sig,clockSig])

theorem ltT (s : Scene A) (hi : i < slots A) : s.T i < s.T (i+1) :=
  s.order hi (by omega) (by omega)

theorem monoT (s : Scene A) {j : ℕ} (le : i ≤ j) (hj : j ≤ slots A) :
    s.T i ≤ s.T j := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    by_cases h : i = j+1
    · exact le_of_eq (congrArg s.T h)
    exact le_trans (ih (by omega) (by omega)) (s.ltT hj).le

theorem before (hi : i < slots A) (lo : s.T i ≤ t) (up : t ≤ s.V i) (b : Bool) :
    s.Extra t (W i b) := by
  refine Extra.back (test_extra ⟨memU hi,(s.tu hi).le⟩ (s.tu hi)
    ⟨memW hi b,(s.tw hi b).le.trans (lo.trans up)⟩ ?_ (missesW A i b))
    ((s.tw hi b).le.trans lo) up
  rw [readW]
  cases b <;> simp [C,U,sig,clockSig]

theorem after (hi : i < slots A) (lt : s.V i < s.T (i+1)) :
    ∃ b, s.Extra (s.T (i+1)) (W i b) := by
  by_contra! lost
  have hu := oldU hi lt
  have hu' := (s.tu hi).trans_lt lt
  have ey (b) : s.Extra (s.T (i+1)) (Y i b) := by
    have hw : s.Here (s.T (i+1)) (W i b) :=
      ⟨memW hi b, (s.tw hi b).le.trans (s.ltT hi).le⟩
    have eq := Classical.byContradiction (fun hn => lost b ⟨hw,hn⟩)
    have hy : s.Here (s.T (i+1)) (Y i b) := ⟨memY hi b,(s.ty hi b).le⟩
    refine ⟨hy,fun h => missesW A i b (Reduction.edge_symm _ _ _ ?_)⟩
    exact (cross hu.1 hy hu' (s.ty hi b) (seesY A i b)).2 hu.1 hw rfl (h.trans eq.symm)
  have bs := (s.core_bill hi).combine (Bill.two (ey false) (ey true) (by simp [Y,sig,clockSig,C]))
    (by
      intro v hv w hw eq
      obtain ⟨hm,he,hr,_⟩ := s.core_spec hi hv
      obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil _ hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl <;>
        exact read_ne ⟨hm,he.le⟩ he (ey _).1 hg (by simp [Y,sig,clockSig]) eq)
  have lim := (bs.add hu (by
    intro v hv eq
    have hr := role_eq (bs.extra v hv).1 hu.1 eq.symm
    rcases List.mem_append.mp hv with h|h
    · obtain ⟨hm,he,_,_,cond⟩ := s.core_spec hi h
      rcases cond hr with hb|hb
      · exact read_ne ⟨hm,he.le⟩ he hu.1 hb (by simp [U,sig,clockSig]) eq.symm
      · exact read_ne ⟨hm,he.le⟩ he hu.1 hb (by simp [U,sig,clockSig]) eq.symm
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl <;> simp [Y,U,sig,clockSig,C] at hr)).limit
  simp [core_len] at lim

end Lax334601Proofs.Scene
