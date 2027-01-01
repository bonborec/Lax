import Lax715214Proofs.Numbering
import Lax715214Proofs.Feasible
import Lax715214Proofs.Compiler
import Lax715214.Recognition

namespace Lax715214Proofs
open Finset Lax715214.Recognition Lax528502.ContractionInput
open Lax228581.Treewidth Lax228581.TwinWidth Lax808846.Ram
open Classical
noncomputable section

/-- An admissible word, with the dimensions and parameter used for the
analysis. Only the word is supplied to the program. -/
structure Instance where
  n : ℕ
  m : ℕ
  k : ℕ
  tape : List ℕ
  small : m ≤ n + 1
  valid : ∃ (G : SimpleGraph (Fin n)) (D : TreeDecomposition G) (order : Fin m ≃ D.Node),
    (∀ i, (D.bag i).card ≤ k+1) ∧ tape = input G D order

namespace Instance

def ctx : Context Instance := ⟨k,n,tape,fun _ => .num 0⟩
def cells (s : Instance) (i : ℕ) := s.tape[i]?.getD 0

def edges (s : Instance) : Edges :=
  (range s.n ×ˢ range s.n).filter fun p => s.cells (p.1*s.n+p.2+1) = 1

def bags (s : Instance) : Family :=
  (range s.m).image fun t => (range s.n).filter fun v =>
    s.cells (s.n*s.n+1+(s.m*s.m+1)+(t*s.n+v)) = 1

theorem len_matrix (m n : ℕ) (R : Fin m → Fin n → Prop) :
    (matrix m n R).length = m*n := by
  induction m with
  | zero => simp [matrix]
  | succ m ih =>
    rw [matrix,List.ofFn_succ,List.flatten_cons,List.length_append,List.length_ofFn]
    have h := ih (fun i => R i.succ)
    unfold matrix at h
    rw [h,Nat.succ_mul,Nat.add_comm]

theorem get_matrix {m n : ℕ} (R : Fin m → Fin n → Prop) (i : Fin m) (j : Fin n) :
    (matrix m n R)[i.val*n+j.val]? = some (bit (R i j)) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [matrix,List.ofFn_succ,List.flatten_cons]
    refine Fin.cases ?_ (fun a => ?_) i
    · simp [List.getElem?_append_left,j.isLt,bit]
    · rw [Fin.val_succ,Nat.succ_mul,List.getElem?_append_right
        (by rw [List.length_ofFn]; omega),List.length_ofFn,
        show a.val*n+n+j.val-n = a.val*n+j.val by omega]
      exact ih (fun i => R i.succ) a

variable {n m k : ℕ} (G : SimpleGraph (Fin n)) (D : TreeDecomposition G)
    (ord : Fin m ≃ D.Node)

theorem len_graph {α : Type} (e : Fin n ≃ α) (H : SimpleGraph α) :
    (graph e H).length = n*n+1 := by rw [graph,List.length_cons,len_matrix]

theorem pos_lt (a b : Fin n) : a.val*n+b.val < n*n := by
  have := Nat.mul_le_mul_right n a.isLt
  rw [Nat.succ_mul] at this
  omega

theorem get_edge (a b : Fin n) :
    (input G D ord)[a.val*n+b.val+1]? = some (bit (G.Adj a b)) := by
  have lt := pos_lt a b
  rw [input,List.getElem?_append_left
    (by rw [List.length_append,len_graph];omega),List.getElem?_append_left
    (by rw [len_graph];omega),graph,List.getElem?_cons_succ]
  exact get_matrix _ a b

theorem get_bag (a : Fin m) (b : Fin n) :
    (input G D ord)[n*n+1+(m*m+1)+(a.val*n+b.val)]? =
      some (bit (b ∈ D.bag (ord a))) := by
  rw [input,List.getElem?_append_right (by rw [List.length_append,len_graph,len_graph];omega),
    List.length_append,len_graph,len_graph,Nat.add_sub_cancel_left]
  exact get_matrix _ a b

theorem order (s : Instance) : s.cells 0 = s.n := by
  obtain ⟨G,D,e,_,eq⟩ := s.valid
  simp [cells,eq,input,graph]

theorem count (s : Instance) : s.cells (s.n*s.n+1) = s.m := by
  obtain ⟨G,D,e,_,eq⟩ := s.valid
  rw [cells,eq,input,List.append_assoc,List.getElem?_append_right (by rw [len_graph]),
    len_graph,Nat.sub_self]
  rfl

theorem read_edge (s : Instance) {a b : ℕ} (ha : a < s.n) (hb : b < s.n) :
    s.cells (a*s.n+b+1) ≤ 1 := by
  obtain ⟨G,D,e,_,eq⟩ := s.valid
  rw [cells,eq,get_edge G D e ⟨a,ha⟩ ⟨b,hb⟩]
  exact bit_le _

theorem read_bag (s : Instance) {a b : ℕ} (ha : a < s.m) (hb : b < s.n) :
    s.cells (s.n*s.n+1+(s.m*s.m+1)+(a*s.n+b)) ≤ 1 := by
  obtain ⟨G,D,e,_,eq⟩ := s.valid
  rw [cells,eq,get_bag G D e ⟨a,ha⟩ ⟨b,hb⟩]
  exact bit_le _

theorem can_n : Can ctx Instance.n :=
  (Can.lit _ 0).read order (Bounded.size ctx)

theorem can_m : Can ctx Instance.m :=
  ((can_n.mul can_n).add (.lit _ 1)).read count
    (((Bounded.size ctx).add (.lit _ 1)).of_le small)

theorem can_vertices : Can ctx (fun s => range s.n) := can_n.range

theorem can_edges : Can ctx edges := by
  unfold edges
  apply Can.filter
  · exact can_vertices.product can_vertices
  apply Can.eqNat
  · apply Can.read
    · have h := can_vertices.product can_vertices
      exact ((h.member.fst.mul (can_n.lift _)).add h.member.snd).add (.lit _ 1)
    · intro; rfl
    · apply (Bounded.lit _ 1).of_le
      intro i
      obtain ⟨a,b⟩ := mem_product.mp i.2.property
      exact i.1.read_edge (mem_range.mp a) (mem_range.mp b)
  · exact .lit _ 1

theorem can_bags : Can ctx bags := by
  unfold bags
  have hn := can_n
  have hm := can_m
  apply Can.image
  · exact hm.range
  apply Can.filter
  · exact hn.range.lift _
  apply Can.eqNat
  · let domain := fun i : Instance => range i.m
    let row := fun j : Member domain => range j.1.n
    have hu := (hn.lift domain).lift row
    have hv := (hm.lift domain).lift row
    have ht := hm.range.member.lift row
    have hb := (hn.range.lift domain).member
    have hi := (((hu.mul hu).add (.lit _ 1)).add ((hv.mul hv).add (.lit _ 1))).add
      ((ht.mul hu).add hb)
    apply hi.read (fun _ => rfl)
    apply (Bounded.lit _ 1).of_le
    exact fun j => j.1.1.read_bag (mem_range.mp j.1.2.property) (mem_range.mp j.2.property)
  · exact .lit _ 1

def make (sz : m ≤ n+1) (wd : ∀ i, (D.bag i).card ≤ k+1) : Instance :=
  ⟨n,m,k,input G D ord,sz,G,D,ord,wd,rfl⟩

theorem numbers (sz : m ≤ n+1) (wd : ∀ i, (D.bag i).card ≤ k+1) :
    Numbers (make G D ord sz wd).edges G Fin.valEmbedding := by
  intro x y
  have h (x y : Fin n) :
      (x.val,y.val) ∈ (make G D ord sz wd).edges ↔ G.Adj x y := by
    rw [edges,mem_filter,mem_product,mem_range,mem_range]
    change (x.val < n ∧ y.val < n) ∧ (input G D ord)[x.val*n+y.val+1]?.getD 0 = 1 ↔ _
    rw [get_edge]
    simp
  change x.val ≠ y.val ∧ _ ↔ _
  constructor
  · rintro ⟨_,u|u⟩
    · exact (h x y).mp u
    · exact ((h y x).mp u).symm
  · exact fun a => ⟨fun e => a.ne (Fin.ext e),.inl ((h x y).mpr a)⟩

theorem bag_family (sz : m ≤ n+1) (wd : ∀ i, (D.bag i).card ≤ k+1) :
    (make G D ord sz wd).bags = univ.image fun i : Fin m =>
      (D.bag (ord i)).map Fin.valEmbedding := by
  have eq (i : Fin m) :
      ((range n).filter fun v =>
        (make G D ord sz wd).cells (n*n+1+(m*m+1)+(i.val*n+v)) = 1) =
      (D.bag (ord i)).map Fin.valEmbedding := by
    ext x
    rw [mem_filter,mem_range,mem_map]
    constructor
    · rintro ⟨hx,h⟩
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      change ((input G D ord)[n*n+1+(m*m+1)+(i.val*n+x)]?).getD 0 = 1 at h
      rw [get_bag G D ord i ⟨x,hx⟩] at h
      exact bit_one.mp h
    · rintro ⟨v,hv,rfl⟩
      refine ⟨v.isLt,?_⟩
      change ((input G D ord)[n*n+1+(m*m+1)+(i.val*n+v.val)]?).getD 0 = 1
      rw [get_bag]
      exact bit_one.mpr hv
  ext A
  simp only [bags,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,mem_range.mp ha⟩,(eq _).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a.val,mem_range.mpr a.isLt,eq a⟩

theorem fin_vertices (n : ℕ) : univ.map (@Fin.valEmbedding n) = range n := by
  ext v
  simp [Fin.valEmbedding,Fin.exists_iff]

theorem compile (h : Can ctx (fun i => Accept i.edges (range i.n))) :
    ∃ (p : Program) (f : ℕ → ℕ) (c : ℕ), Computable f ∧
      ∀ (n m k : ℕ) (G : SimpleGraph (Fin n)) (D : TreeDecomposition G)
        (order : Fin m ≃ D.Node),
        m ≤ n + 1 → (∀ i, (D.bag i).card ≤ k + 1) →
        let x := input G D order
        let bound := f k * (n + 1) ^ c
        ∀ W : ℕ, bound + x.length + 1 < 2 ^ W →
          ∃ (t b : ℕ), t ≤ bound ∧ RunsTo W p x [b] t ∧
            b ≤ 1 ∧ (b = 1 ↔ HasTwinWidthAtMost G 2) := by
  obtain ⟨s,p,hp⟩ := h.work
  obtain ⟨f,hf,c,hc⟩ := (Budget.lit (s.space+6) + p).bound
  refine ⟨Machine.program s,f,c,hf.to_comp,?_⟩
  intro n m k G D order sz wd x bound W fit
  let i := make G D order sz wd
  obtain ⟨t,ht,et⟩ := hp i
  have le : s.space+6+t ≤ bound := (Nat.add_le_add_left ht _).trans (hc k n)
  let b := bit (Accept i.edges (range i.n))
  have ev : Machine.Eval x s (.num 0) (.num b) t := et
  obtain ⟨u,hu,eu⟩ := Machine.runsTo ev (w := W) (by omega)
  refine ⟨u,b,hu.trans le,eu,bit_le _,bit_one.trans ?_⟩
  rw [← fin_vertices]
  exact (numbers G D order sz wd).iff

end Instance
end
end Lax715214Proofs
