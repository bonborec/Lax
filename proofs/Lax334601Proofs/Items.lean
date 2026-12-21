import Lax334601Proofs.Clock

namespace Lax334601Proofs.Scene
open Lax334601.ThreePartition Body Role Vertex
variable {A : Instance} {s : Scene A} {t : ℕ} {x y z : Vertex}

variable {a b c : Piece A} {i j : ℕ} {g : Role}

theorem group_split (hx : x ∈ group a) (mx : ∀ v ∈ group a, s.time v ≤ s.time x)
    (hy : y ∈ group a) (lt : s.time y < s.time x) :
    s.Bill (s.time x) (group a) := by
  refine split_clique (fun _ hv => gmem hv) ?_ ?_ ?_ hx mx hy lt
  · intro v hv w hw ne
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hv
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hw
    have d' : g ≠ r := fun eq => ne (by rw [eq])
    simp [Z,edge,d']
  · intro v hv w hw
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hw
    have hn : g ≠ Role.h ∧ g ≠ d := by
      exact (show ∀ g ∈ itemRoles, g ≠ Role.h ∧ g ≠ d by decide) _ hg
    simp [Z,sig,itemRead,S]
    split_ifs <;> simp [hn.1,hn.2]
  · change itemRoles.Nodup
    decide

theorem last_pair (hx : x ∈ group a) (mx : ∀ v ∈ group a, s.time v ≤ s.time x) :
    s.Extra (s.time x) (P a) ∧ s.Extra (s.time x) (L a) := by
  by_cases sync : ∀ v ∈ group a, s.time v = s.time x
  · exact ⟨arrive_extra (gmem (inP a)) (sync _ (inP a)) (by rw [readP]; simp),
      arrive_extra (gmem (inL a)) (sync _ (inL a)) (by rw [readL]; simp)⟩
  push Not at sync
  obtain ⟨y,hy,ne⟩ := sync
  have hb := group_split hx mx hy (lt_of_le_of_ne (mx _ hy) ne)
  exact ⟨hb.extra _ (inP a),hb.extra _ (inL a)⟩

theorem last_ne (hx : x ∈ group a) (mx : ∀ v ∈ group a, s.time v ≤ s.time x)
    (hi : i ≤ slots A) : s.time x ≠ s.T i := by
  intro eq
  have hf := last_pair hx mx
  rw [eq] at hf
  exact exclude_two hi hf.1 hf.2 (by simp [readP,ClosedRole])
    (by rw [readL]; split <;> simp [ClosedRole]) (by rw [readP,readL]; split <;> decide)

theorem last_gt (_hx : x ∈ group a) (mx : ∀ v ∈ group a, s.time v ≤ s.time x) :
    s.T 0 < s.time x := by
  by_contra! h
  have hz : s.Here (s.T 0) (D a false) :=
    ⟨gmem (inD a false),(mx _ (inD a false)).trans h⟩
  have aux {w : Clock} (hm : clock 0 w ∈ initialList) :
      s.Here (s.T 0) (clock 0 w) ∧ s.time (clock 0 w) = s.T 0 :=
    ⟨(s.initial_bill.extra _ hm).1,s.sync (s.initial_bill.extra _ hm).1.1⟩
  obtain ⟨h₁,e₁⟩ := aux (w := .q1) (by simp [initialList])
  have extra := test_extra h₁ e₁ hz (by simp [C,sig,clockSig,D,Z])
    (by simp [D,Z,edge,mixed,show 0 ≠ 2*slots A by have := slots_pos A; omega])
  have bad := s.initial_bill.add extra (by
    intro v hv eq
    have hr := role_eq hz (s.initial_bill.extra v hv).1 eq
    simp only [initialList,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
    · exact read_ne ⟨memW (slots_pos A) false,(s.tw (slots_pos A) false).le⟩
        (s.tw (slots_pos A) false) hz (g := f2) (by simp [readW])
        (by rw [readD]; simp [S]) eq.symm
    all_goals simp [W,sig,clockSig,D,Z,C] at hr)
  have := bad.limit
  change 7 ≤ 6 at this
  omega

theorem late_split (hx : x ∈ group a) (lt : s.T (slots A) < s.time x)
    (bl : s.Bill (s.time x) (group a)) : False := by
  have contra (w : Vertex) (hw : s.Extra (s.time x) w)
      (r : (sig A w).1 = Role.h ∨ (sig A w).1 = Role.d) : False := by
    have hu := bl.diff_role hw (by
      intro v hv eq
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
      have hn := (show ∀ g ∈ itemRoles, g ≠ Role.h ∧ g ≠ d by decide) g hg
      change _ = g at eq
      grind)
    exact (by decide : ¬7 ≤ 6) hu.limit
  have hz : s.Here (s.time x) x := ⟨gmem hx,le_rfl⟩
  have he : s.Here (s.time x) (E (slots A - 1)) := by
    have hn := slots_pos A
    have eq : slots A - 1 + 1 = slots A := by omega
    unfold E
    rw [eq]
    have hm : clock (2*slots A) .e ∈ vertices A := by simp [mem_clock,clockGroup]
    exact ⟨hm,(s.sync hm).le.trans lt.le⟩
  have hb (b' : Bool) : s.time (H A b') < s.time x := (s.th b').trans_lt lt
  have hh (b' : Bool) : s.Here (s.time x) (H A b') := ⟨memH A b',(hb b').le⟩
  have h₀ : s.Here (s.time x) (H₀ A) := ⟨memH₀ A,s.th₀.le.trans lt.le⟩
  unfold E at he
  rw [show slots A - 1 + 1 = slots A by have := slots_pos A; omega] at he
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
  simp only [itemRoles,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
  · exact contra _ (test_extra hz rfl he (by simp [Z,sig,clockSig,itemRead])
      (by simp [Z,edge,mixed,clockSig])) (by simp [sig,clockSig])
  · exact contra _ (old_extra (hh false) hz (hb false) rfl (by simp [H,Z,edge,mixed,clockSig])
      (by simp [H,Z,sig,clockSig,itemRead])) (Or.inl rfl)
  · exact contra _ (old_extra (hh true) hz (hb true) rfl (by simp [H,Z,edge,mixed,clockSig])
      (by simp [H,Z,sig,clockSig,itemRead])) (Or.inl rfl)
  · exact contra _ (old_extra (hh true) hz (hb true) rfl (by simp [H,Z,edge,mixed,clockSig])
      (by simp [H,Z,sig,clockSig,itemRead])) (Or.inl rfl)
  all_goals exact contra _ (test_extra hz rfl h₀ (by simp [H₀,Z,sig,clockSig,itemRead])
    (by simp [H₀,Z,edge,mixed,clockSig])) (Or.inl rfl)

def four (a : Piece A) := [P a,L a,D a false,D a true]

theorem four_bill (he : ∀ x ∈ group a, s.time x = t) : s.Bill t (four a) := by
  apply Bill.of_roles
  · simp only [four,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨arrive_extra (gmem (inP a)) (he _ (inP a)) (by simp [readP]),
      arrive_extra (gmem (inL a)) (he _ (inL a)) (by simp [readL]),
      arrive_extra (gmem (inD a false)) (he _ (inD a false)) (by simp [readD]),
      arrive_extra (gmem (inD a true)) (he _ (inD a true)) (by simp [readD])⟩
  · simp only [four,List.map_cons,List.map_nil,readP,readL,readD]
    split <;> decide

theorem late_joint (he : ∀ x ∈ group a, s.time x = t)
    (lt : s.T (slots A) < t) : False := by
  have b := four_bill he
  have hd (v) : s.Here t (D a v) := ⟨gmem (inD a v),(he _ (inD a v)).le⟩
  have hh (v) : s.Here t (H A v) := ⟨memH A v,(s.th v).le.trans lt.le⟩
  have h₀ : s.Here t (H₀ A) := ⟨memH₀ A,s.th₀.le.trans lt.le⟩
  have miss (v) : ¬edge A (H₀ A) (D a v) := by simp [H₀,D,Z,edge,mixed,clockSig]
  have e₀ := test_extra (hd false) (he _ (inD a false)) h₀
    (by rw [readD]; simp [H₀,sig,clockSig]) (miss false)
  have e₁ := test_extra (hd true) (he _ (inD a true)) (hh false)
    (by rw [readD]; simp [H,sig,clockSig]) (by simp [H,D,Z,edge,mixed,clockSig,C])
  have e₂ := test_extra (hd false) (he _ (inD a false)) (hh true)
    (by rw [readD]; simp [H,sig,clockSig]) (by simp [H,D,Z,edge,mixed,clockSig,C])
  have cr (v) := (cross (hh v) (hd v) ((s.th v).trans_lt lt) (he _ (inD a v))
    (by cases v <;> simp [H,D,Z,edge,mixed,clockSig,C]))
  have bn (v) : s.col t (H A v) ≠ s.col t (H₀ A) :=
    fun eq => miss v ((cr v).2 h₀ (hd v) eq rfl)
  have ne : s.col t (H A true) ≠ s.col t (H A false) := by
    intro eq
    have := (cr true).2 (hh false) (hd true) eq rfl
    simp [H,D,Z,edge,mixed,clockSig,C] at this
  have bs : s.Bill t [H A true,H A false,H₀ A] :=
    ⟨by simp [e₀,e₁,e₂],by simp [bn,ne]⟩
  have hu := bs.combine b (by
    intro v hv w hw eq
    have hr := role_eq (bs.extra v hv).1 (b.extra w hw).1 eq
    have hvr : (sig A v).1 = Role.h := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl <;> rfl
    rw [hvr] at hr
    simp only [four,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl <;> simp [readP,readL,readD,C] at hr
    split at hr <;> contradiction)
  exact (by decide : ¬7 ≤ 6) hu.limit

theorem in_slot (hi : i ≤ slots A) (lo : s.T 0 < t) (up : t < s.T i)
    (miss : ∀ j ≤ slots A, t ≠ s.T j) :
    ∃ r, r < i ∧ s.T r < t ∧ t < s.T (r+1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rcases lt_or_gt_of_ne (miss i (by omega)) with lt|lt
    · obtain ⟨r,hr,l,h⟩ := ih (by omega) lt
      exact ⟨r,by omega,l,h⟩
    · exact ⟨i,by omega,lt,up⟩

theorem same_slot (hi : i < slots A) (lo : s.T i < t) (up : t < s.T (i+1))
    (bl : s.Bill t (group a)) : False := by
  have huge {v} (h : s.Bill t (v::group a)) : False := (by decide : ¬7 ≤ 6) h.limit
  rcases lt_or_ge t (s.V i) with h|h
  · have ew := before hi lo.le h.le false
    apply huge (bl.add ew ?_)
    intro v hv eq
    have hr := role_eq ew.1 (bl.extra v hv).1 eq
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hv
    change c1 = g at hr
    subst g
    exact future_ne (bl.extra _ (inD a false)).1 ew.1 (memU hi)
      (h.trans_eq (s.tu hi).symm) (seesD a i false)
      (missesW A i false) eq.symm
  · have eu := (oldU hi (lt_of_le_of_lt h up)).back ((s.tu hi).le.trans h) up.le
    apply huge (bl.diff_role eu ?_)
    intro v hv
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
    exact (show ∀ g ∈ itemRoles, Role.h ≠ g by decide) g hg

noncomputable def whenP (s : Scene A) (a : Piece A) := s.time (P a)

theorem location (s : Scene A) (a : Piece A) :
    (∀ x ∈ group a, s.time x = s.whenP a) ∧
    ∃ i < slots A, s.T i < s.whenP a ∧ s.whenP a < s.T (i+1) := by
  obtain ⟨x,hx,mx⟩ := max_time s (l := group a) (by exact List.ne_nil_of_mem (inP a))
  have miss := fun i => last_ne hx mx (i := i)
  have both : (∀ y ∈ group a, s.time y = s.time x) ∨ s.Bill (s.time x) (group a) := by
    by_cases h : ∀ y ∈ group a, s.time y = s.time x
    · exact Or.inl h
    push Not at h
    obtain ⟨y,hy,ne⟩ := h
    exact Or.inr (group_split hx mx hy (lt_of_le_of_ne (mx _ hy) ne))
  have endlt : s.time x < s.T (slots A) := by
    rcases lt_or_gt_of_ne (miss _ le_rfl) with h|h
    · exact h
    exact False.elim (both.elim (fun he => late_joint he h) (late_split hx h))
  obtain ⟨i,hi,lo,up⟩ := in_slot le_rfl (last_gt hx mx) endlt miss
  have joint := both.resolve_right (same_slot hi lo up)
  unfold whenP
  rw [joint _ (inP a)]
  exact ⟨joint,i,hi,lo,up⟩

noncomputable def pos (s : Scene A) (a : Piece A) := Classical.choose (s.location a).2
theorem pos_spec (s : Scene A) (a : Piece A) :
    s.pos a < slots A ∧ s.T (s.pos a) < s.whenP a ∧ s.whenP a < s.T (s.pos a+1) :=
  Classical.choose_spec (s.location a).2

def Center (s : Scene A) (a : Piece A) := s.whenP a = s.V (s.pos a)

theorem pextra (s : Scene A) (a : Piece A) : s.Extra (s.whenP a) (P a) :=
  (four_bill (s.location a).1).extra _ (by simp [four])

theorem AtPos (s : Scene A) (a : Piece A) (hi : i < slots A) (lo : s.T i < s.whenP a)
    (up : s.whenP a < s.T (i+1)) : s.pos a = i := by
  obtain ⟨hp,hl,hu⟩ := s.pos_spec a
  rcases lt_trichotomy (s.pos a) i with h|h|h
  · exact False.elim ((s.monoT (show s.pos a+1 ≤ i from h) hi.le).not_gt (lo.trans hu))
  · exact h
  · exact False.elim ((s.monoT (show i+1 ≤ s.pos a from h) hp.le).not_gt (hl.trans up))

end Lax334601Proofs.Scene
