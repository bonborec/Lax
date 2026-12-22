import Lax334601Proofs.Items

namespace Lax334601Proofs.Scene
open Lax334601Proofs.Indexing Body Role Vertex
variable {A : Instance} {s : Scene A} {t : ℕ} {x y z : Vertex}
variable {a b c : Piece A} {i j : ℕ} {g : Role}

theorem diff_parity (h : s.whenP a = s.whenP b) : a.k % 2 = b.k % 2 := by
  by_contra ne
  have ha := (s.location a).1
  have hb := (s.location b).1
  rw [← h] at hb
  let l := [P a,L a,L b,D a false,D a true,D b false,D b true]
  have bc : s.Bill (s.whenP a) l := by
    refine Bill.arrive ?_ ?_
    · have aug : ∀ {w}, w ∈ group a → (sig A w).2 ≠ [] →
          w ∈ vertices A ∧ s.time w = s.whenP a ∧ (sig A w).2 ≠ [] :=
        fun hm hn => ⟨gmem hm,ha _ hm,hn⟩
      have bug : ∀ {w}, w ∈ group b → (sig A w).2 ≠ [] →
          w ∈ vertices A ∧ s.time w = s.whenP a ∧ (sig A w).2 ≠ [] :=
        fun hm hn => ⟨gmem hm,hb _ hm,hn⟩
      simp only [l,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨aug (inP a) (by simp [readP]),aug (inL a) (by simp [readL]),
        bug (inL b) (by simp [readL]),aug (inD a false) (by simp [readD]),
        aug (inD a true) (by simp [readD]),bug (inD b false) (by simp [readD]),
        bug (inD b true) (by simp [readD])⟩
    · simp only [l,List.map_cons,List.map_nil,key,readP,readL,readD,S]
      split_ifs <;> first | omega | decide
  exact (by decide : ¬7 ≤ 6) bc.limit

def Neighbor (a b : Piece A) := a.j = b.j ∧ (a.k+1 = b.k ∨ b.k+1 = a.k)
theorem Neighbor.symm (h : Neighbor a b) : Neighbor b a := ⟨h.1.symm,h.2.symm⟩
theorem path_edge (a b : Piece A) : edge A (P a) (P b) ↔ Neighbor a b := by
  simp [P,Z,edge,Neighbor]
theorem Neighbor.separate (h : Neighbor a b) (s : Scene A) : s.whenP a ≠ s.whenP b := by
  intro eq
  have := diff_parity eq
  rcases h.2 with he|he <;> omega
theorem Neighbor.retain (h : Neighbor a b) (lo : s.whenP a ≤ t) (up : t ≤ s.whenP b) :
    s.Extra t (P a) := by
  have lt := lt_of_le_of_ne (lo.trans up) (h.separate s)
  exact (old_extra ⟨gmem (inP a),lt.le⟩ (s.pextra b).1 lt rfl
    ((path_edge _ _).mpr h) (by simp [readP])).back lo up

def Interior (a : Piece A) := 1 < a.k ∧ a.k < 14*A.a a.j

theorem has_neighbor (a : Piece A) : ∃ b, Neighbor a b := by
  have ha := A.bounds a.j a.hj
  have hk := a.hk
  by_cases h : a.k = 1
  · exact ⟨⟨a.j,2,a.hj,by omega,by omega⟩,rfl,Or.inl (by simp [h])⟩
  · exact ⟨⟨a.j,a.k-1,a.hj,by omega,by have := a.bound; omega⟩,rfl,Or.inr (by simp; omega)⟩

theorem different_neighbor (hne : a ≠ b) :
    (∃ c, Neighbor a c ∧ ¬Neighbor b c) ∨ (∃ c, Neighbor b c ∧ ¬Neighbor a c) := by
  obtain ⟨c,hc⟩ := has_neighbor a
  by_cases hb : Neighbor b c
  · have eq := hc.1.trans hb.1.symm
    have ne : a.k ≠ b.k := fun e => hne (Piece.ext eq e)
    have ha := A.bounds a.j a.hj
    have hk := a.hk
    have bk := b.hk
    have al := a.bound
    have bl := b.bound
    rw [← eq] at bl
    rcases lt_or_gt_of_ne ne with lt|lt
    · by_cases h : 1 < a.k
      · exact Or.inl ⟨⟨a.j,a.k-1,a.hj,by omega,by omega⟩,by simp [Neighbor]; omega,
          by simp [Neighbor]; omega⟩
      · have : b.k ≤ 3 := by have := hc.2; have := hb.2; omega
        exact Or.inr ⟨⟨a.j,b.k+1,a.hj,by omega,by omega⟩,by simp [Neighbor,eq],
          by simp [Neighbor]; omega⟩
    · by_cases h : 1 < b.k
      · exact Or.inr ⟨⟨a.j,b.k-1,a.hj,by omega,by omega⟩,by simp [Neighbor,eq]; omega,
          by simp [Neighbor]; omega⟩
      · have : a.k ≤ 3 := by have := hc.2; have := hb.2; omega
        exact Or.inl ⟨⟨a.j,a.k+1,a.hj,by omega,by omega⟩,by simp [Neighbor],
          by simp [Neighbor]; omega⟩
  · exact Or.inl ⟨c,hc,hb⟩

theorem together_diff (hne : a ≠ b) (ha : s.whenP a = t) (hb : s.whenP b = t) :
    s.col t (P a) ≠ s.col t (P b) := by
  have one {a b c : Piece A} (ha : s.whenP a = t) (hb : s.whenP b = t)
      (ac : Neighbor a c) (bc : ¬Neighbor b c) : s.col t (P a) ≠ s.col t (P b) := by
    have pa : s.Here t (P a) := ⟨gmem (inP a),ha.le⟩
    have pb : s.Here t (P b) := ⟨gmem (inP b),hb.le⟩
    rcases lt_or_gt_of_ne (ha.symm ▸ ac.separate s : t ≠ s.whenP c) with lt|lt
    · exact future_ne pa pb (gmem (inP c)) lt ((path_edge _ _).mpr ac)
        (mt (path_edge _ _).mp bc)
    · intro eq
      have he := (cross ⟨gmem (inP c),lt.le⟩ pa lt ha ((path_edge _ _).mpr ac.symm)).2
        ⟨gmem (inP c),lt.le⟩ pb rfl eq
      exact bc ((path_edge _ _).mp he).symm
  rcases different_neighbor hne with ⟨c,ac,bc⟩|⟨c,bc,ac⟩
  · exact one ha hb ac bc
  · exact (one hb ha bc ac).symm


theorem price (s : Scene A) (a : Piece A) :
    s.Bill (s.whenP a) [L a, D a false, D a true] := by
  have b := four_bill (s.location a).1
  exact ⟨fun _ h => b.extra _ (List.mem_cons_of_mem _ h), (List.nodup_cons.mp b.distinct).2⟩

theorem two_paths (s : Scene A) (a : Piece A) {t : ℕ} (ht : s.whenP a = t)
    {w v : Vertex} (bill : s.Bill t [w,v])
    (sep : ∀ x ∈ [w,v], (sig A x).1 = Role.h ∨ (sig A x).1 = c1 ∨ (sig A x).1 = c2)
    (diff : ∀ x ∈ [w,v], ∀ b, s.col t x ≠ s.col t (D a b))
    (p q : Piece A) (ep : s.Extra t (P p)) (eq : s.Extra t (P q)) :
    s.col t (P p) = s.col t (P q) := by
  subst t
  have pr := s.price a
  have bl := bill.combine pr (by
    intro x hx y hy he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · have h := role_eq (bill.extra x hx).1 (pr.extra _ (by simp : L a ∈ _)).1 he
      have := sep x hx
      rw [readL] at h
      split at h <;> grind
    · exact diff _ hx false he
    · exact diff _ hx true he)
  have no : ∀ x ∈ [w,v] ++ [L a, D a false,D a true], (sig A x).1 ≠ b1 := by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · have := sep x hx; grind
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl <;> simp [readL,readD,C]
      split <;> decide
  have ne (r : Piece A) (hr : s.Extra (s.whenP a) (P r)) (x) (hx : x ∈ [w,v] ++ [L a,D a false,D a true]) :
      s.col (s.whenP a) (P r) ≠ s.col (s.whenP a) x :=
    fun e => no _ hx (role_eq (bl.extra x hx).1 hr.1 e.symm)
  by_contra hn
  have big := (bl.add eq (ne _ eq)).add ep (List.forall_mem_cons.mpr ⟨hn,ne _ ep⟩)
  exact (by decide : ¬7 ≤ 6) big.limit

theorem away_unique (ha : ¬s.Center a) (b : Piece A) (hb : s.Extra (s.whenP a) (P b)) :
    s.col (s.whenP a) (P a) = s.col (s.whenP a) (P b) := by
  obtain ⟨hi,lo,up⟩ := s.pos_spec a
  have hz (v) : s.Here (s.whenP a) (D a v) :=
    ⟨gmem (inD a v),((s.location a).1 _ (inD a v)).le⟩
  have sigW (b') : (sig A (W (s.pos a) b')).1 = c1 ∨ (sig A (W (s.pos a) b')).1 = c2 := by
    rw [readW]; cases b' <;> simp [C]
  rcases lt_or_gt_of_ne ha with lt|lt
  · have ew := before hi lo.le lt.le
    refine two_paths s a rfl (Bill.two (ew false) (ew true) (by rw [readW,readW]; simp [C]))
      ?_ ?_ a b (s.pextra a) hb
    · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨Or.inr (sigW _),Or.inr (sigW _)⟩
    · intro w hw v
      have diff (u' : Bool) := future_ne (hz v) (ew u').1 (memU hi)
        (lt.trans_eq (s.tu hi).symm) (seesD a _ v) (missesW A _ u')
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl <;> exact (diff _).symm
  · obtain ⟨u',hu'⟩ := after hi (lt.trans up)
    have ew := hu'.back ((s.tw hi u').le.trans lo.le) up.le
    have eu := (oldU hi (lt.trans up)).back ((s.tu hi).le.trans lt.le) up.le
    refine two_paths s a rfl (Bill.two eu ew (by rw [readW]; cases u' <;> simp [U,sig,clockSig,C])) ?_ ?_
      a b (s.pextra a) hb
    · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨Or.inl rfl,Or.inr (sigW _)⟩
    · intro w hw v
      have hc := cross eu.1 (hz v) ((s.tu hi).trans_lt lt) ((s.location a).1 _ (inD a v))
        (Reduction.edge_symm _ _ _ (seesD a _ v))
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl
      · exact hc.1
      · intro he
        exact missesW A _ _ (Reduction.edge_symm _ _ _ (hc.2 eu.1 ew.1 rfl he.symm))

theorem away_future (ha : ¬s.Center a) (h : Neighbor a b) : s.whenP a < s.whenP b := by
  rcases lt_or_gt_of_ne (h.separate s) with lt|lt
  · exact lt
  have hb := h.symm.retain lt.le le_rfl
  exact False.elim ((cross hb.1 (s.pextra a).1 lt rfl ((path_edge _ _).mpr h.symm)).1
    (away_unique ha b hb).symm)

theorem away_single (ha : ¬s.Center a) (h : s.whenP b = s.whenP a) : b = a := by
  by_contra hn
  exact together_diff hn h rfl (away_unique ha b (h ▸ s.pextra b)).symm

def firstPiece (A : Instance) (j : ℕ) (hj : j < 3*A.m) : Piece A :=
  ⟨j,1,hj,by decide,by have := A.bounds j hj; omega⟩

theorem propagate {Q : Piece A → Prop} (localStep : ∀ a b, Neighbor a b → Q a → Q b)
    (hj : a.j = b.j) (ha : Q a) : Q b := by
  have first (u : Piece A) : Q u → Q (firstPiece A u.j u.hj) := by
    induction u using WellFounded.induction (measure (fun v : Piece A => v.k)).wf with
    | h u ih =>
      intro hu
      by_cases h : u.k = 1
      · rwa [← show u = firstPiece A u.j u.hj from Piece.ext rfl h]
      have hp := u.hk
      let v : Piece A := ⟨u.j,u.k-1,u.hj,by omega,by have := u.bound; omega⟩
      exact ih v (show v.k < u.k by simp [v]; omega)
        (localStep u v ⟨rfl,Or.inr (by simp [v]; omega)⟩ hu)
  have last (u : Piece A) : Q (firstPiece A u.j u.hj) → Q u := by
    induction u using WellFounded.induction (measure (fun v : Piece A => v.k)).wf with
    | h u ih =>
      intro hu
      by_cases h : u.k = 1
      · rwa [show u = firstPiece A u.j u.hj from Piece.ext rfl h]
      have hp := u.hk
      let v : Piece A := ⟨u.j,u.k-1,u.hj,by omega,by have := u.bound; omega⟩
      exact localStep v u ⟨rfl,Or.inl (by simp [v]; omega)⟩
        (ih v (show v.k < u.k by simp [v]; omega) hu)
  have eq : firstPiece A a.j a.hj = firstPiece A b.j b.hj := Piece.ext hj rfl
  exact last b (eq ▸ first a ha)

theorem one_away (hb : ¬s.Center b) (hi : Interior b)
    (hj : a.j = b.j) : ¬s.whenP a < s.whenP b := by
  intro lt
  have cut : ∃ p q, Neighbor p q ∧ s.whenP p < s.whenP b ∧ s.whenP b ≤ s.whenP q := by
    by_contra! h
    exact (lt_irrefl _) (propagate (Q := fun p => s.whenP p < s.whenP b) h hj lt)
  obtain ⟨p,q,pq,hp,hq⟩ := cut
  have gt : s.whenP b < s.whenP q := by
    rcases hq.eq_or_lt with he|hl
    · have eq := away_single hb he.symm
      subst q
      exact False.elim (hp.not_ge (away_future hb pq.symm).le)
    · exact hl
  have eq := away_unique hb p (pq.retain hp.le hq)
  have all (r : Piece A) (hr : Neighbor b r) : Neighbor p r := by
    have gh := away_future hb hr
    by_contra hn
    exact future_ne (s.pextra b).1 (pq.retain hp.le hq).1 (gmem (inP r))
      gh ((path_edge _ _).mpr hr) (mt (path_edge _ _).mp hn) eq
  obtain ⟨lo,up⟩ := hi
  have prev := all ⟨b.j,b.k-1,b.hj,by omega,by omega⟩ ⟨rfl,Or.inr (by simp; omega)⟩
  have next := all ⟨b.j,b.k+1,b.hj,by omega,by omega⟩ ⟨rfl,Or.inl rfl⟩
  have eq' : p = b := by
    simp only [Neighbor] at prev next
    exact Piece.ext prev.1 (by omega)
  subst p
  exact lt_irrefl _ hp

theorem exceptions (ha : ¬s.Center a) (hb : ¬s.Center b) (ia : Interior a) (ib : Interior b)
    (hj : a.j = b.j) : a = b :=
  away_single hb (le_antisymm (le_of_not_gt (one_away ha ia hj.symm))
    (le_of_not_gt (one_away hb ib hj)))


theorem center_old (ha : s.Center a) (eq : s.whenP b = s.whenP a) (ne : b ≠ a)
    (hc : Neighbor c a) : s.whenP a < s.whenP c := by
  rcases lt_or_gt_of_ne (hc.separate s) with lt|lt
  · have ea := s.pextra a
    have eb : s.Extra (s.whenP a) (P b) := eq ▸ s.pextra b
    have ec := hc.retain lt.le le_rfl
    have hcr := cross ec.1 ea.1 lt rfl ((path_edge _ _).mpr hc)
    have hcb : s.col (s.whenP a) (P c) ≠ s.col (s.whenP a) (P b) := by
      intro h
      exact ((path_edge b a).mp (hcr.2 eb.1 ea.1 h rfl)).separate s eq
    have bp : s.Bill (s.whenP a) [P c,P b,P a] :=
      ⟨by simp [ea,eb,ec],by simp [hcb,hcr.1,together_diff ne eq rfl]⟩
    have hu := arrive_extra (memU (s.pos_spec a).1) ((s.tu (s.pos_spec a).1).trans ha.symm)
      (by simp [U,sig,clockSig])
    have hrole : ∀ v ∈ [L a,D a false,D a true],
        (sig A v).1 ≠ b1 ∧ (sig A v).1 ≠ Role.h := by
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,readL,readD]
      split <;> simp [C]
    have bx := (s.price a).diff_role hu (fun x hx => (hrole x hx).2.symm)
    have big := bp.combine bx (by
      intro x hx y hy he
      have h := role_eq (bp.extra x hx).1 (bx.extra y hy).1 he
      have hx' : (sig A x).1 = b1 := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> rfl
      rcases List.mem_cons.mp hy with rfl|hy
      · rw [hx'] at h; contradiction
      · exact (hrole _ hy).1 (h.symm.trans hx'))
    exact False.elim ((by decide : ¬7 ≤ 6) big.limit)
  · exact lt

theorem beyond (ha : s.Center a) (hc : Neighbor a c) (lt : s.whenP a < s.whenP c) :
    s.T (s.pos a+1) < s.whenP c := by
  obtain ⟨hi,lo,up⟩ := s.pos_spec a
  rcases lt_or_gt_of_ne (last_ne (inP c) (fun v hv => ((s.location c).1 v hv).le)
    (i := s.pos a+1) hi) with l|l
  · have eq := s.AtPos c hi (lo.trans lt) l
    have hn : ¬s.Center c := by
      unfold Center
      rw [eq,← show s.whenP a = _ from ha]
      exact lt.ne'
    exact False.elim (lt.not_ge (away_future hn hc.symm).le)
  · exact l

theorem center_unique (ha : s.Center a) (hb : s.Center b) (eq : s.pos a = s.pos b) :
    a = b := by
  by_contra ne
  have he : s.whenP a = s.whenP b := by
    exact Eq.trans ha (Eq.trans (congrArg s.V eq) (Eq.symm hb))
  let t := s.T (s.pos a+1)
  have lastA (c) (ac : Neighbor a c) : t < s.whenP c :=
    beyond ha ac (center_old ha he.symm (Ne.symm ne) ac.symm)
  have lastB (c) (bc : Neighbor b c) : t < s.whenP c := by
    unfold t
    rw [eq]
    exact beyond hb bc (center_old hb he ne bc.symm)
  have le : s.whenP a ≤ t := (s.pos_spec a).2.2.le
  have le' : s.whenP b ≤ t := he ▸ le
  have ea : s.Extra t (P a) := by
    obtain ⟨c,hc⟩ := has_neighbor a
    exact hc.retain le (lastA c hc).le
  have eb : s.Extra t (P b) := by
    obtain ⟨c,hc⟩ := has_neighbor b
    exact hc.retain le' (lastB c hc).le
  have sep : s.col t (P a) ≠ s.col t (P b) := by
    rcases different_neighbor ne with ⟨c,ac,bc⟩|⟨c,bc,ac⟩
    · exact future_ne ea.1 eb.1 (gmem (inP c)) (lastA c ac) ((path_edge _ _).mpr ac)
        (mt (path_edge _ _).mp bc)
    · exact (future_ne eb.1 ea.1 (gmem (inP c)) (lastB c bc) ((path_edge _ _).mpr bc)
        (mt (path_edge _ _).mp ac)).symm
  obtain ⟨l,bl,hr,hl⟩ := s.count (i := s.pos a+1) (s.pos_spec a).1
  have no (x) (hx : x ∈ l) : (sig A x).1 ≠ b1 := by
    have := hr x hx
    unfold ClosedRole at this
    grind
  have bl' := bl.diff_role eb (fun x hx => (no x hx).symm)
  have bad := bl'.add ea (List.forall_mem_cons.mpr
    ⟨sep,fun x hx e => no x hx (role_eq (bl.extra x hx).1 ea.1 e.symm)⟩)
  have := bad.limit
  simp only [List.length_cons] at this
  omega

end Lax334601Proofs.Scene
