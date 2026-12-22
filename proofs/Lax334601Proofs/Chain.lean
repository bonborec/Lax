import Lax334601Proofs.Copies
import Lax334601Proofs.Reduction
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Sort

namespace Lax334601Proofs.Chain
open Lax334601Proofs.Indexing Lax271696.CliqueExpr Body Reduction Expression Copies
open Role Atom
variable {A : Instance}

abbrev N (A : Instance) := (output A).length
abbrev Tree (A : Instance) := Expr (N A) 17
abbrev Copy := Fin 137

theorem role_in (g : Role) : g ∈ roles := by cases g <;> decide
theorem dummy_in (A : Instance) (r : Role) : dummy r ∈ block A := by
  simp [block,role_in]
theorem univ_in (A : Instance) : universal ∈ block A := by simp [block]
theorem probe_in (A : Instance) {t} (ht : t ∈ tests) : probe t ∈ block A := by
  simp [block, ht]
theorem body_in {v} (h : v ∈ vertices A) : body v ∈ block A := by simp [block,h]

theorem present (i : Copy) {a} (ha : a ∈ block A) :
    (i.val,a) ∈ output A := by
  exact List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,List.mem_map.mpr ⟨a,ha,rfl⟩⟩

noncomputable def ix (A : Instance) (i : Copy) (a : Atom) : Fin (N A) :=
  if ha : a ∈ block A then Classical.choose (List.mem_iff_get.mp (present i ha))
  else Classical.choose (List.mem_iff_get.mp (present i (univ_in A)))

@[simp] theorem get_ix (i : Copy) {a} (ha : a ∈ block A) :
    (output A).get (ix A i a) = (i.val,a) := by
  rw [ix, dif_pos ha]
  exact Classical.choose_spec (List.mem_iff_get.mp (present i ha))

theorem ix_adj (i j : Copy) {a b} (ha : a ∈ block A) (hb : b ∈ block A) :
    (Reduction.graph A).Adj (ix A i a) (ix A j b) ↔ adjacent A (i.val,a) (j.val,b) := by
  change adjacent A _ _ ↔ _
  rw [get_ix i ha, get_ix j hb]

theorem noB1 (v : Vertex) : b1 ∉ (sig A v).2 := by
  cases v with
  | clock r v =>
    cases v <;> simp [sig, clockSig, S] <;> split_ifs <;> decide
  | item j k g =>
    simp [sig,itemRead,S]
    split_ifs <;> decide

theorem pivot (i j : Copy) {a} (ha : a ∈ block A) (hne : a ≠ universal) :
    (Reduction.graph A).Adj (ix A i universal) (ix A j a) ↔ j ≤ i := by
  rw [ix_adj i j (univ_in A) ha]
  have h₁ : layer a < 4 := by cases a <;> simp_all [layer]
  have h₂ : b1 ∉ (signature A a).2 := by
    cases a with
    | body v => exact noB1 v
    | dummy => simp [signature]
    | universal => contradiction
    | probe t =>
      have ht : t ∈ tests := by simpa [block] using ha
      change b1 ∉ t
      exact (show ∀ l ∈ tests, b1 ∉ l by decide) t ht
  have hw : ¬ within A universal a := by cases a <;> simp [within]
  unfold adjacent across
  simp only [hw, show layer universal = 4 from rfl, show signature A universal = (b1,roles) from rfl,
    role_in,h₂,h₁]
  simp
  exact ⟨fun h => h.elim le_of_lt (fun he => le_of_eq (Fin.ext he)), fun h =>
    (lt_or_eq_of_le h).imp_right (congrArg Fin.val)⟩

def Full (e : Tree A) (i : Copy) := ∀ a ∈ block A, ix A i a ∈ verts e
def Touch (e : Tree A) (i : Copy) := ∃ a ∈ block A, ix A i a ∈ verts e
open scoped Classical in
noncomputable def fulls (e : Tree A) := Finset.univ.filter (Full e)
open scoped Classical in
noncomputable def cuts (e : Tree A) :=
  Finset.univ.filter (fun i => Touch e i ∧ ¬ Full e i)

@[simp] theorem mem_fulls {e : Tree A} {i} : i ∈ fulls e ↔ Full e i := by simp [fulls]
@[simp] theorem mem_cuts {e : Tree A} {i} : i ∈ cuts e ↔ Touch e i ∧ ¬Full e i := by
  simp [cuts]

variable {e a b : Tree A}

theorem cut_witness {i : Copy} (h : i ∈ cuts e) :
    ∃ v ∈ block A, v ≠ universal ∧ (ix A i universal ∈ verts e ↔ ix A i v ∉ verts e) := by
  obtain ⟨⟨x,hx,px⟩,nf⟩ := mem_cuts.mp h
  by_cases hp : ix A i universal ∈ verts e
  · unfold Full at nf
    push Not at nf
    obtain ⟨y,hy,ny⟩ := nf
    exact ⟨y,hy,by rintro rfl; contradiction, iff_of_true hp ny⟩
  · exact ⟨x,hx,by rintro rfl; contradiction, iff_of_false hp (not_not.mpr px)⟩

theorem cuts_le (h : Context (Reduction.graph A) e) : (cuts e).card ≤ 34 := by
  let f := (cuts e).orderIsoOfFin rfl
  choose v hv using fun i => cut_witness (f i).property
  apply split_bound h (fun i => ix A (f i).val universal) (fun i => ix A (f i).val (v i))
  · exact fun i => (hv i).2.2
  · intro i j
    rw [pivot _ _ (hv j).1 (hv j).2.1]
    exact f.le_iff_le

def probeAt (i : Fin 18) : Atom := (tests.map probe ++ [universal]).get i
theorem probeAt_in (A : Instance) (i : Fin 18) : probeAt i ∈ block A := by
  unfold block
  rw [List.append_assoc]
  exact List.mem_append_right _ (List.get_mem _ _)

def reads : Atom → List Role
  | probe t => t
  | universal => roles
  | _ => []

theorem probes_distinct : ∀ i j : Fin 18, i ≠ j →
    ∃ g ∈ roles, ¬ (g ∈ reads (probeAt i) ↔ g ∈ reads (probeAt j)) := by
  set_option maxRecDepth 8000 in
    set_option maxHeartbeats 2000000 in
      decide

theorem probe_dummy {i j : Copy} (h : j < i) (s : Fin 18) (g : Role) :
    (Reduction.graph A).Adj (ix A i (probeAt s)) (ix A j (dummy g)) ↔ g ∈ reads (probeAt s) := by
  rw [ix_adj _ _ (probeAt_in A s) (dummy_in A g)]
  have he : (signature A (probeAt s)).2 = reads (probeAt s) := by
    have hu : ∀ z : Fin 18, (∃ t ∈ tests, probeAt z = probe t) ∨ probeAt z = universal := by decide
    rcases hu s with ⟨t,_,ht⟩|ht <;> rw [ht] <;> rfl
  have lt : j.val < i.val := h
  simp [adjacent,across,ne_of_lt lt,ne_of_gt lt,lt,he,show signature A (dummy g) = (g,[]) from rfl]

theorem order (h : Context (Reduction.graph A) e) {i j : Copy}
    (hi : Full e i) (hj : ¬Touch e j) : i < j := by
  by_contra ng
  rcases lt_or_eq_of_le (not_lt.mp ng) with lt|rfl
  · have hb := outside_bound h (fun s => ix A i (probeAt s))
      (fun s => hi _ (probeAt_in A s)) (by
        intro s t ne
        obtain ⟨g,_,hg⟩ := probes_distinct s t ne
        exact ⟨ix A j (dummy g), fun he => hj ⟨_,dummy_in A g,he⟩, by
          rw [probe_dummy lt,probe_dummy lt]; exact hg⟩)
    omega
  · exact hj ⟨_,univ_in A,hi _ (univ_in A)⟩


theorem unique_side (h : Context (Reduction.graph A) (.union a b)) {i j : Copy}
    (hi : Full a i) (hj : Full b j) : False := by
  have ab := order h.left hi (j := j) (by
    rintro ⟨x,hx,p⟩
    exact separate h.valid p (hj x hx))
  have ba := order h.flip.left hj (j := i) (by
    rintro ⟨x,hx,p⟩
    exact separate h.valid (hi x hx) p)
  exact lt_asymm ab ba

theorem jump (h : Context (Reduction.graph A) (.union a b))
    (hb : ∀ i, ¬Full b i) :
    (fulls (.union a b)).card ≤ (fulls a).card + 34 := by
  have sub : fulls (.union a b) ⊆ fulls a ∪ cuts a := by
    intro i hi
    have hu := mem_fulls.mp hi
    simp only [Finset.mem_union, mem_fulls, mem_cuts]
    by_cases ha : Full a i
    · exact Or.inl ha
    refine Or.inr ⟨?_,ha⟩
    by_contra ht
    apply hb i
    intro x hx
    exact (Finset.mem_union.mp (hu x hx)).resolve_left (fun hm => ht ⟨x,hx,hm⟩)
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (cuts_le h.left) _))

theorem threshold (h : Context (Reduction.graph A) e) (q : ℕ) (pos : 0 < q)
    (big : q ≤ (fulls e).card) :
    ∃ t : Tree A, Below t e ∧ q ≤ (fulls t).card ∧ (fulls t).card < q + 34 := by
  induction e with
  | leaf x l =>
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (lt_of_lt_of_le pos big)
    have f := mem_fulls.mp hi
    have h₁ := Finset.mem_singleton.mp (f _ (univ_in A))
    have h₂ := Finset.mem_singleton.mp (f _ (dummy_in A b1))
    have he := congrArg (output A).get (h₁.trans h₂.symm)
    rw [get_ix _ (univ_in A),get_ix _ (dummy_in A b1)] at he
    simp at he
  | addEdges _ _ _ ih =>
    obtain ⟨t,ht,lo,up⟩ := ih h.join big
    exact ⟨t,.join ht,lo,up⟩
  | relabel _ _ _ ih =>
    obtain ⟨t,ht,lo,up⟩ := ih h.relabel big
    exact ⟨t,.rename ht,lo,up⟩
  | union a b ia ib =>
    by_cases ha : q ≤ (fulls a).card
    · obtain ⟨t,ht,lo,up⟩ := ia h.left ha
      exact ⟨t,.left ht,lo,up⟩
    by_cases hb : q ≤ (fulls b).card
    · obtain ⟨t,ht,lo,up⟩ := ib h.flip.left hb
      exact ⟨t,.right ht,lo,up⟩
    refine ⟨_,.self,big,?_⟩
    by_cases hn : ∀ i, ¬Full b i
    · have := jump h hn
      omega
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    have hj := jump h.flip (fun _ hf => unique_side h hf hi)
    have he : fulls (.union a b) = fulls (.union b a) := by
      ext
      simp only [mem_fulls, Full, verts, Finset.union_comm]
    rw [he]
    omega

theorem find_untouched (h : Context (Reduction.graph A) a) (s : Finset Copy)
    (big : (fulls a).card + 34 < s.card) : ∃ i ∈ s, ¬Touch a i := by
  have le := (Finset.card_union_le (fulls a) (cuts a)).trans
    (Nat.add_le_add_left (cuts_le h) _)
  obtain ⟨i,hi,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (le.trans_lt big)
  simp only [Finset.mem_union,mem_fulls,mem_cuts] at hn
  exact ⟨i,hi,by tauto⟩

theorem three (v : ValidFor e (Reduction.graph A)) :
    ∃ (lo hi : Tree A) (i j k : Copy), Below lo hi ∧ Context (Reduction.graph A) hi ∧
      i < j ∧ j < k ∧ Full lo i ∧ ¬Touch lo j ∧ Full hi j ∧ ¬Touch hi k := by
  have he : fulls e = Finset.univ := by ext; simp [Full,v.verts_eq]
  obtain ⟨hi,hb,hg,hu⟩ := threshold (root v) 69 (by decide)
    (by rw [he,Finset.card_univ,Fintype.card_fin]; decide)
  have hc := hb.context (root v)
  obtain ⟨lo,hl,hp,hlow⟩ := threshold hc 1 (by decide) (by omega)
  have lc := hl.context hc
  obtain ⟨i,hi'⟩ := Finset.card_pos.mp hp
  obtain ⟨j,hj,nj⟩ := find_untouched lc (fulls hi) (by omega)
  obtain ⟨k,_,nk⟩ := find_untouched hc Finset.univ
    (by rw [Finset.card_univ,Fintype.card_fin]; omega)
  have fi := mem_fulls.mp hi'
  have fj := mem_fulls.mp hj
  exact ⟨lo,hi,i,j,k,hl,hc,order lc fi nj,order hc fj nk,fi,nj,fj,nk⟩


end Lax334601Proofs.Chain
