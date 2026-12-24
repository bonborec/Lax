import Lax334601Proofs.Ram.Indexed
import Lax271696.GraphEncoding

namespace Lax334601Proofs.CSR
open Machine Lax271696.GraphEncoding
variable {V : Type} {l : List V} {E : V → V → Prop} {x y : V} {i j : ℕ}
open scoped Classical
noncomputable section

def entry (p : Prop) (j : ℕ) := if p then [j] else []

def row (l : List V) (E : V → V → Prop) (x : V) :=
  stream l (fun y i => entry (E x y) i)

def targets (l : List V) (E : V → V → Prop) :=
  l.flatMap (row l E)

def cut (l : List V) (E : V → V → Prop) := start l (row l E)

def offsets (l : List V) (E : V → V → Prop) :=
  (List.range (l.length+1)).map (cut l E)

def encode (l : List V) (E : V → V → Prop) :=
  l.length :: cut l E l.length / 2 :: (offsets l E ++ targets l E)

theorem row_mem : i ∈ row l E x ↔ ∃ y, l[i]? = some y ∧ E x y := by
  constructor
  · intro hm
    obtain ⟨⟨y,j⟩,hp,h⟩ := List.mem_flatMap.mp hm
    change i ∈ entry (E x y) j at h
    unfold entry at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨y,List.mk_mem_zipIdx_iff_getElem?.mp hp,by assumption⟩
    · simp at h
  · rintro ⟨y,hy,he⟩
    exact List.mem_flatMap.mpr ⟨(y,i),List.mk_mem_zipIdx_iff_getElem?.mpr hy,by simp [entry,he]⟩

theorem row_length (l : List V) (E : V → V → Prop) (x) :
    (row l E x).length = tally l (fun y _ => flag (E x y)) := by
  have he (p : Prop) (i : ℕ) : (entry p i).length = flag p := by
    by_cases h : p <;> simp [h,entry]
  simp only [row,stream,List.length_flatMap,he,tally]

def degree (E : V → V → Prop) (l : List V) (x : V) :=
  (l.map fun y => flag (E x y)).sum

def arcs (E : V → V → Prop) (l m : List V) :=
  (l.map (degree E m)).sum

theorem row_degree (l : List V) (E : V → V → Prop) (x : V) :
    (row l E x).length = degree E l x := by
  rw [row_length]
  induction l with
  | nil => rfl
  | cons y l ih => rw [tally_cons,ih]; simp [degree]

theorem cut_last (l : List V) (E : V → V → Prop) :
    cut l E l.length = (targets l E).length := by simp [cut,start,targets]

theorem arc_length (l : List V) (E : V → V → Prop) :
    (targets l E).length = arcs E l l := by
  simp only [targets,List.length_flatMap,row_degree,arcs]

theorem arcs_cons (sym : ∀ x y, E x y → E y x) (l m : List V) (x) :
    arcs E l (x::m) = degree E l x + arcs E l m := by
  induction l with
  | nil => simp [arcs,degree]
  | cons y l ih =>
    have he : E y x ↔ E x y := ⟨sym _ _,sym _ _⟩
    simp only [arcs,degree,List.map_cons,List.sum_cons,he] at ih ⊢
    omega

theorem even (sym : ∀ x y, E x y → E y x) (no : ∀ x, ¬E x x) (l : List V) :
    ∃ m, arcs E l l = 2*m := by
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons x l ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m + degree E l x,?_⟩
    rw [arcs_cons sym]
    have eq : degree E (x::l) x = degree E l x := by simp [degree,no]
    have left : arcs E (x::l) l = degree E l x + arcs E l l := by simp [arcs]
    rw [eq,left,hm]
    omega

@[simp] theorem offsets_length : (offsets l E).length = l.length+1 := by simp [offsets]

@[simp] theorem header (l : List V) (E : V → V → Prop) :
    vertexCount (encode l E) = l.length := rfl

theorem read_offset (hi : i ≤ l.length) : offset (encode l E) i = cut l E i := by
  rw [offset,encode,List.getD_eq_getElem?_getD,Nat.add_comm]
  rw [List.getElem?_cons_succ,List.getElem?_cons_succ,List.getElem?_append_left
    (by rw [offsets_length]; omega)]
  have lt : i < (List.range (l.length+1)).length := by simpa using Nat.lt_succ_of_le hi
  simp [offsets,List.getElem?_eq_getElem lt]

theorem read_target (l : List V) (E : V → V → Prop) (j : ℕ) :
    target (encode l E) j = ((targets l E)[j]?).getD 0 := by
  rw [target,header,encode,List.getD_eq_getElem?_getD,
    show 3 + l.length + j = l.length+1+j+1+1 by omega,
    List.getElem?_cons_succ,List.getElem?_cons_succ,List.getElem?_append_right
      (by rw [offsets_length]; omega),offsets_length,Nat.add_sub_cancel_left]

theorem block_size (hi : i < l.length) :
    cut l E (i+1) = cut l E i + (row l E l[i]).length := by
  unfold cut start
  rw [List.take_succ_eq_append_getElem hi,List.flatMap_append,List.length_append]
  simp

theorem block_access (hi : i < l.length) (hj : j < (row l E l[i]).length) :
    target (encode l E) (cut l E i + j) = (row l E l[i])[j] := by
  rw [read_target]
  have eq : targets l E = (l.take i).flatMap (row l E) ++
      (row l E l[i] ++ (l.drop (i+1)).flatMap (row l E)) := by
    have := congrArg (List.flatMap (row l E)) (List.take_append_drop i l)
    rw [List.drop_eq_getElem_cons hi,List.flatMap_append,List.flatMap_cons] at this
    exact this.symm
  rw [eq,cut,start,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left hj,List.getElem?_eq_getElem hj]
  rfl

theorem row_block (hi : i < l.length) (v : ℕ) :
    v ∈ row l E l[i] ↔ ∃ j, cut l E i ≤ j ∧ j < cut l E (i+1) ∧ target (encode l E) j = v := by
  rw [block_size hi]
  constructor
  · intro hm
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hm
    exact ⟨cut l E i + j,by omega,by omega,(block_access hi hj).trans eq⟩
  · rintro ⟨j,lo,up,rfl⟩
    have lt : j-cut l E i < (row l E l[i]).length := by omega
    rw [show j = cut l E i + (j-cut l E i) by omega,block_access hi lt]
    exact List.getElem_mem _

theorem entry_lt (hj : j < (targets l E).length) : target (encode l E) j < l.length := by
  rw [read_target,List.getElem?_eq_getElem hj,Option.getD_some]
  obtain ⟨v,_,hm⟩ := List.mem_flatMap.mp (List.getElem_mem hj)
  obtain ⟨y,hy,_⟩ := row_mem.mp hm
  exact (List.getElem?_eq_some_iff.mp hy).choose


/-- Each row contains precisely the indices of its neighbors, so the count
in the header is half the total length of the rows. -/
theorem valid (l : List V) (E : V → V → Prop)
    (sym : ∀ x y, E x y → E y x) (no : ∀ x, ¬E x x)
    (G : SimpleGraph (Fin l.length))
    (adj : ∀ i j, G.Adj i j ↔ E (l.get i) (l.get j)) :
    EncodesGraph (encode l E) l.length G := by
  have length : (targets l E).length = 2 * edgeCount (encode l E) := by
    change (targets l E).length = 2 * (cut l E l.length / 2)
    obtain ⟨m,hm⟩ := even sym no l
    rw [cut_last,arc_length,hm]
    omega
  constructor
  · exact header _ _
  · rw [← length]
    simp only [encode,List.length_cons,List.length_append,offsets_length]
    omega
  · rw [read_offset (Nat.zero_le _)]
    simp [cut,start]
  · rw [read_offset le_rfl,cut_last,length]
  · intro i hi
    rw [read_offset hi.le,read_offset hi,block_size hi]
    exact Nat.le_add_right _ _
  · intro j hj
    exact entry_lt (by rwa [length])
  · intro i j
    rw [read_offset i.isLt.le,read_offset i.isLt,← row_block i.isLt,row_mem,adj]
    simp

end
end Lax334601Proofs.CSR
