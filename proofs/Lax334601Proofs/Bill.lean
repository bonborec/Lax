import Lax334601Proofs.Scene

namespace Lax334601Proofs.Scene
open Lax334601Proofs.Indexing Body Role Vertex
variable {A : Instance} {s : Scene A} {t : ℕ} {x y z : Vertex}

structure Bill (s : Scene A) (t : ℕ) (l : List Vertex) : Prop where
  extra : ∀ x ∈ l, s.Extra t x
  distinct : (l.map (s.col t)).Nodup

variable {l m : List Vertex}

theorem Bill.limit (b : s.Bill t l) : l.length ≤ 6 := by
  let colors := (l.map (s.col t)) ++ roles.map (s.base t)
  have hn : colors.Nodup := by
    refine List.nodup_append.mpr ⟨b.distinct, List.Nodup.map (s.base_inj t) (by decide), ?_⟩
    intro i hi j hj
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hj
    exact (b.extra v hv).off g
  have hc := Finset.card_le_univ colors.toFinset
  rw [List.toFinset_card_of_nodup hn, Fintype.card_fin] at hc
  simp only [colors,List.length_append,List.length_map,show roles.length = 11 from rfl] at hc
  omega

theorem Bill.add (b : s.Bill t l) (hx : s.Extra t x)
    (diff : ∀ y ∈ l, s.col t x ≠ s.col t y) : s.Bill t (x::l) := by
  refine ⟨?_,List.nodup_cons.mpr ⟨?_,b.distinct⟩⟩
  · exact List.forall_mem_cons.mpr ⟨hx,b.extra⟩
  · intro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    exact diff _ hy he.symm

theorem Bill.combine (b : s.Bill t l) (b' : s.Bill t m)
    (diff : ∀ x ∈ l, ∀ y ∈ m, s.col t x ≠ s.col t y) : s.Bill t (l ++ m) := by
  refine ⟨fun x hx => (List.mem_append.mp hx).elim (b.extra x) (b'.extra x),?_⟩
  rw [List.map_append]
  refine List.nodup_append.mpr ⟨b.distinct,b'.distinct,?_⟩
  intro i hi j hj
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hj
  exact diff _ hv _ hw

theorem Bill.diff_role (b : s.Bill t l) (hx : s.Extra t x)
    (diff : ∀ y ∈ l, (sig A x).1 ≠ (sig A y).1) : s.Bill t (x::l) :=
  b.add hx fun y hy eq => diff y hy (role_eq hx.1 (b.extra y hy).1 eq)

theorem Bill.of_roles (hex : ∀ x ∈ l, s.Extra t x)
    (hd : (l.map fun x => (sig A x).1).Nodup) : s.Bill t l := by
  induction l with
  | nil => exact ⟨hex,by simp⟩
  | cons x l ih =>
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hex
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hd
    exact (ih hb hnd).diff_role ha fun y hy eq => hne (List.mem_map.mpr ⟨y,hy,eq.symm⟩)

/-- The role and the neighbors among the old dummies distinguish simultaneous arrivals. -/
def key (A : Instance) (v : Vertex) :=
  ((sig A v).1, (sig A v).2.toFinset)

theorem eq_key (hx : s.Here t x) (tx : s.time x = t) (hy : s.Here t y)
    (ty : s.time y = t) (eq : s.col t x = s.col t y) : key A x = key A y := by
  refine Prod.ext ?_ ?_
  · exact role_eq hx hy eq
  apply Finset.ext
  intro g
  simp only [key,List.mem_toFinset]
  constructor
  · intro hr
    exact Classical.byContradiction fun hn => read_ne hx tx hy hr hn eq
  · intro hr
    exact Classical.byContradiction fun hn => read_ne hy ty hx hr hn eq.symm

theorem arrive_extra (hx : x ∈ vertices A) (tx : s.time x = t) (h : (sig A x).2 ≠ []) :
    s.Extra t x := by
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil _ h
  subst t
  exact Extra.by_read s hx hg

theorem Bill.arrive (h : ∀ x ∈ l, x ∈ vertices A ∧ s.time x = t ∧ (sig A x).2 ≠ [])
    (hd : (l.map (key A)).Nodup) : s.Bill t l := by
  induction l with
  | nil => exact ⟨by simp,by simp⟩
  | cons x l ih =>
    obtain ⟨⟨hx,tx,hx'⟩,hl⟩ := List.forall_mem_cons.mp h
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hd
    refine (ih hl hnd).add (arrive_extra hx tx hx') ?_
    intro y hy eq
    obtain ⟨hy',ty,_⟩ := hl y hy
    exact hne (List.mem_map.mpr ⟨y,hy,eq_key ⟨hy',ty.le⟩ ty ⟨hx,tx.le⟩ tx eq.symm⟩)

theorem Bill.two (hx : s.Extra t x) (hy : s.Extra t y)
    (hn : (sig A x).1 ≠ (sig A y).1) : s.Bill t [x,y] :=
  Bill.of_roles (by simp [hx,hy]) (by simp [hn])

end Lax334601Proofs.Scene
