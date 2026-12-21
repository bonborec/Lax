import Lax334601Proofs.Groups
import Lax334601Proofs.Bill

namespace Lax334601Proofs.Scene
open Lax334601.ThreePartition Body Role Vertex
variable {A : Instance} {s : Scene A} {t : ℕ} {x y z : Vertex}

theorem max_time (s : Scene A) {l : List Vertex} (hn : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, s.time y ≤ s.time x := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : xs = []
    · exact ⟨x,by simp,by simp [h]⟩
    obtain ⟨z,hz,hm⟩ := ih h
    rcases le_total (s.time x) (s.time z) with le|le
    · exact ⟨z,by simp [hz],List.forall_mem_cons.mpr ⟨le,hm⟩⟩
    · exact ⟨x,by simp,List.forall_mem_cons.mpr ⟨le_rfl,fun y hy => (hm y hy).trans le⟩⟩

/-- At the last arrival of a split clique, every vertex needs an extra color
if no member sees any dummy of a role in the clique. -/
theorem split_clique {l : List Vertex}
    (mem : ∀ x ∈ l, x ∈ vertices A)
    (cl : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → edge A x y)
    (miss : ∀ x ∈ l, ∀ y ∈ l, (sig A x).1 ∉ (sig A y).2)
    (roles : (l.map fun x => (sig A x).1).Nodup)
    (hx : x ∈ l) (mx : ∀ z ∈ l, s.time z ≤ s.time x)
    (hy : y ∈ l) (lt : s.time y < s.time x) : s.Bill (s.time x) l := by
  have here (v) (hv : v ∈ l) : s.Here (s.time x) v := ⟨mem v hv,mx v hv⟩
  apply Bill.of_roles _ roles
  intro z hz
  rcases (mx z hz).eq_or_lt with he|hl
  · exact new_extra (here y hy) (here z hz) lt he
      (cl y hy z hz (by rintro rfl; omega)) (miss z hz y hy)
  · exact old_extra (here z hz) (here x hx) hl rfl
      (cl z hz x hx (by rintro rfl; omega)) (miss z hz x hx)

def guardRoles (A : Instance) (r : ℕ) :=
  if r = 2*slots A then guards ++ [Role.h] else guards

theorem guard_mem {r : ℕ} (hr : r ≤ 2*slots A) {g : Role} (hg : g ∈ guardRoles A r) :
    clock r (.guard g) ∈ vertices A := by
  apply mem_clock.mpr
  refine ⟨hr,?_⟩
  by_cases h : g ∈ guards
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨g,h,rfl⟩)
  unfold guardRoles at hg
  split_ifs at hg with he
  · simp [h] at hg
    subst g r
    simp [clockGroup]
  · contradiction

noncomputable def tick (s : Scene A) (r : ℕ) := s.time (clock r (.guard b1))

theorem guard_sync {r : ℕ} (hr : r ≤ 2*slots A) (s : Scene A) {g : Role}
    (hg : g ∈ guardRoles A r) : s.time (clock r (.guard g)) = s.tick r := by
  let l := (guardRoles A r).map fun i => clock r (.guard i)
  have size : 7 ≤ l.length := by
    simp only [l,List.length_map,guardRoles]
    split <;> decide
  obtain ⟨x,hx,mx⟩ := max_time s (l := l) (by intro eq; rw [eq] at size; contradiction)
  have he (y) (hy : y ∈ l) : s.time y = s.time x := by
    by_contra hn
    have bill : s.Bill (s.time x) l := by
      refine split_clique ?_ ?_ ?_ ?_ hx mx hy (lt_of_le_of_ne (mx _ hy) hn)
      · intro w hw
        obtain ⟨_,hd,rfl⟩ := List.mem_map.mp hw
        exact guard_mem hr hd
      · intro v hv w hw ne
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
        simpa [edge] using ne
      · intro v _ w hw
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
        simp [sig,clockSig]
      · simp only [l, List.map_map,Function.comp_def,sig,clockSig]
        unfold guardRoles
        split <;> decide
    have := bill.limit
    omega
  have hb : b1 ∈ guardRoles A r := by unfold guardRoles; split <;> decide
  exact (he _ (List.mem_map.mpr ⟨g,hg,rfl⟩)).trans
    (he _ (List.mem_map.mpr ⟨b1,hb,rfl⟩)).symm

def missed (A : Instance) (r : ℕ) (v : Clock) :=
  (guardRoles A r).filter (fun g => !((clockSig A r v).2.contains g))

theorem enough {r : ℕ} {v : Clock} (hv : v ∈ clockGroup A r) :
    6 ≤ (missed A r v).length := by
  by_cases hr : r = 2*slots A
  · subst r
    cases v <;> simp only [missed,guardRoles,clockSig,S,if_true] <;> (try split_ifs) <;> decide
  · have hh : v ≠ Clock.h2 := by
      intro he
      subst v
      unfold clockGroup at hv
      dsimp only at hv
      split_ifs at hv <;> first | contradiction | omega
    cases v <;> first | contradiction | (simp only [missed,guardRoles,clockSig,S,if_neg hr]; (try split_ifs) <;> decide)

theorem sync {r : ℕ} {v : Clock} (s : Scene A) (hv : clock r v ∈ vertices A) :
    s.time (clock r v) = s.tick r := by
  obtain ⟨hr,hm⟩ := mem_clock.mp hv
  by_contra hn
  let l := (missed A r v).map fun g => clock r (.guard g)
  let t := max (s.time (clock r v)) (s.tick r)
  have here : s.Here t (clock r v) := ⟨hv,le_max_left _ _⟩
  have pair (x) (hx : x ∈ l) :
      s.Extra t (clock r v) ∧ s.Extra t x ∧ s.col t (clock r v) ≠ s.col t x := by
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hg',hgn⟩ := List.mem_filter.mp hg
    have hg'' : g ∉ (clockSig A r v).2 := by simpa using hgn
    have tg := guard_sync hr s hg'
    have guard : s.Here t (clock r (.guard g)) :=
      ⟨guard_mem hr hg',tg.trans_le (le_max_right _ _)⟩
    have ne : v ≠ .guard g := fun eq => hn (eq.symm ▸ tg)
    have he : edge A (clock r v) (clock r (.guard g)) := by simp [edge,ne]
    have miss : (sig A (clock r v)).1 ∉ (sig A (clock r (.guard g))).2 := by simp [sig,clockSig]
    rcases lt_or_gt_of_ne hn with lt|lt
    · have hlt : s.time (clock r v) < t := lt.trans_le (le_max_right _ _)
      have eq := tg.trans (max_eq_right lt.le).symm
      exact ⟨old_extra here guard hlt eq he miss,new_extra here guard hlt eq he hg'',
        (cross here guard hlt eq he).1⟩
    · have hlt : s.time (clock r (.guard g)) < t := tg.trans_lt (lt.trans_le (le_max_left _ _))
      have eq := (max_eq_left lt.le).symm
      have he' := Reduction.edge_symm A _ _ he
      exact ⟨new_extra guard here hlt eq he' miss,old_extra guard here hlt eq he' hg'',
        (cross guard here hlt eq he').1.symm⟩
  have len : 6 ≤ l.length := by simpa [l] using enough hm
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l (by intro eq; rw [eq] at len; contradiction)
  have bill : s.Bill t l := by
    apply Bill.of_roles (fun z hz => (pair z hz).2.1)
    simp only [l,List.map_map,Function.comp_def,sig,clockSig,missed]
    apply List.Nodup.map (fun _ _ h => h)
    apply List.Nodup.filter
    unfold guardRoles
    split <;> decide
  have h := (bill.add (pair x hx).1 (fun y hy => (pair y hy).2.2)).limit
  rw [List.length_cons] at h
  omega

end Lax334601Proofs.Scene
