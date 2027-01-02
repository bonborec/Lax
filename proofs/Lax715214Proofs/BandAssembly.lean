import Lax715214Proofs.BandBoard

namespace Lax715214Proofs.Band

open Role Finset
open scoped Classical

@[simp] theorem local_layer {N : ℕ} (c : Cell N) (k : Fin 4) :
    localLayer (layer c k) = k := Fin.ext (by simp only [localLayer,layer]; omega)

namespace Board
variable (B : Board)

noncomputable def clauses (i : Layer B.total) :=
  (B.contents (cell i) (localLayer i)).image (B.literal (cell i))

theorem literal_inj (c : Cell B.total) (h : B.Active c) : Function.Injective (B.literal c) :=
  fun _ _ e => Prod.ext (B.name_inj c h (congrArg Prod.fst e))
    (congrArg (fun u : Lit B.total => u.2.2) e)

theorem clause_size (i : Layer B.total) :
    (B.clauses i).card = (B.contents (cell i) (localLayer i)).card := by
  by_cases h : B.Active (cell i)
  · exact card_image_of_injective _ (B.literal_inj _ h)
  · simp [clauses,contents,h]

theorem active_of_mem {c : Cell B.total} {k} {l} (m : l ∈ B.contents c k) : B.Active c := by
  by_contra h
  simp [contents,h] at m

noncomputable def spec : Spec B.total where
  cols := B.cols
  positive := B.wide
  few := B.cols_lt
  clause := B.clauses
  small i := by
    rw [clause_size, contents]
    split
    · exact pattern_size ..
    · simp
  blank i h := by
    have e : ¬B.Active (cell i) := by simp [Active,cell,h]
    simp [clauses,contents,e]
  distinct i u hu v hv e := by
    obtain ⟨l,m,rfl⟩ := mem_image.mp hu
    obtain ⟨l',m',rfl⟩ := mem_image.mp hv
    have a := B.active_of_mem m
    have h := B.name_inj _ a e
    simp only [contents,if_pos a,rowPattern] at m m'
    exact congrArg _ (pattern_distinct _ _ _ _ _ l m l' m' h)
  near i l m := by
    obtain ⟨u,n,rfl⟩ := mem_image.mp m
    obtain ⟨a,b,e⟩ := B.of_active _ (B.active_of_mem n)
    unfold relevant
    rw [e]
    exact B.near a b u.1
  aligned i l m := by
    obtain ⟨u,n,rfl⟩ := mem_image.mp m
    obtain ⟨a,b,e⟩ := B.of_active _ (B.active_of_mem n)
    rw [e,contents_box] at n
    unfold location
    rw [e]
    exact B.aligned a b _ u n

theorem clause_layer (c : Cell B.total) (k : Fin 4) :
    B.spec.clause (layer c k) = (B.contents c k).image (B.literal c) := by
  simp only [spec,clauses,cell_layer,local_layer]

theorem clause_card (c : Cell B.total) (k : Fin 4) :
    (B.spec.clause (layer c k)).card = (B.contents c k).card := by
  simpa only [spec,cell_layer,local_layer] using B.clause_size (layer c k)

theorem test_edge (c : Cell B.total) (k : Fin 4) (p : Point) (b : Bool) (t : Triple B.total) :
    testEdge B.spec ((layer c k,p),b) t ↔
      ∃ l ∈ B.contents c k, b = downBit l.1 ∧ designates (B.literal c l) t := by
  simp only [testEdge,clause_layer,exists_mem_image,literal]

end Board
end Lax715214Proofs.Band
