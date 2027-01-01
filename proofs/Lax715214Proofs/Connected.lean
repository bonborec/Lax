import Lax715214Proofs.Colors
import Lax715214Proofs.Closure

namespace Lax715214Proofs
open Finset Relation Classical
noncomputable section

def Path (E : Edges) (X : Vertices) (a b : ℕ) :=
  ReflTransGen (fun u v => u ∈ X ∧ v ∈ X ∧ Adj E u v) a b

def Conn (E : Edges) (X : Vertices) :=
  X.Nonempty ∧ ∀ x ∈ X, ∀ y ∈ X, Path E X x y

def Touch (E : Edges) (X Y : Vertices) :=
  ∃ x ∈ X, ∃ y ∈ Y, x = y ∨ Adj E x y

/-- Every bramble is hit by one bag of the given family. -/
def Hits (E : Edges) (V : Vertices) (bags : Family) :=
  ∀ F : Family, (∀ D ∈ F, D ⊆ V ∧ Conn E D) → (∀ D ∈ F, ∀ T ∈ F, Touch E D T) →
    ∃ B ∈ bags, ∀ D ∈ F, (D ∩ B).Nonempty

def component (E : Edges) (V : Vertices) (a : ℕ) : Vertices :=
  closure V (fun s b => a = b ∨ ∃ u ∈ s, Adj E u b)
def comps (E : Edges) (V : Vertices) : Family := V.image (component E V)
def nbhd (E : Edges) (V D : Vertices) : Vertices :=
  (V \ D).filter fun x => ∃ y ∈ D, Adj E x y

variable {E : Edges} {V U X Y Z D B S T : Vertices} {F : Family} {a b c : ℕ}

theorem Path.refl (E : Edges) (X : Vertices) (a : ℕ) : Path E X a a :=
  ReflTransGen.refl

theorem Path.step (h : Path E X a b) (hb : b ∈ X) (hc : c ∈ X) (bc : Adj E b c) :
    Path E X a c := ReflTransGen.tail h ⟨hb,hc,bc⟩

theorem Path.trans (h : Path E X a b) (k : Path E X b c) : Path E X a c :=
  ReflTransGen.trans h k

theorem Path.symm (h : Path E X a b) : Path E X b a := by
  induction h with
  | refl => exact .refl _ _ _
  | tail h s ih => exact ReflTransGen.head ⟨s.2.1,s.1,s.2.2.symm⟩ ih

theorem Path.mono (h : Path E X a b) (le : X ⊆ Y) : Path E Y a b := by
  induction h with
  | refl => exact .refl _ _ _
  | tail h s ih => exact ih.step (le s.1) (le s.2.1) s.2.2

theorem Path.induct {p : ℕ → Prop} (h : Path E X a b) (ha : p a)
    (step : ∀ u ∈ X, ∀ v ∈ X, Adj E u v → p u → p v) : p b := by
  induction h with
  | refl => exact ha
  | tail h s ih => exact step _ s.1 _ s.2.1 s.2.2 ih

theorem Path.cut (h : Path E X a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u ∈ X, ∃ v ∈ X, Adj E u v ∧ u ∈ S ∧ v ∉ S := by
  by_contra! no
  exact hb (h.induct (p := (· ∈ S)) ha no)

theorem Conn.closed (h : Conn E X) (ha : a ∈ X) (hS : a ∈ S)
    (closed : ∀ u ∈ X, ∀ v ∈ X, Adj E u v → u ∈ S → v ∈ S) : X ⊆ S :=
  fun _ hx => (h.2 a ha _ hx).induct hS closed

theorem Conn.add (h : Conn E X) (ha : a ∈ X) (e : Adj E a b) : Conn E (insert b X) := by
  have ia : a ∈ insert b X := mem_insert_of_mem ha
  have ib : b ∈ insert b X := mem_insert_self _ _
  have via (x) (hx : x ∈ insert b X) : Path E (insert b X) a x := by
    rcases mem_insert.mp hx with rfl|hx
    · exact (Path.refl _ _ _).step ia ib e
    · exact (h.2 _ ha _ hx).mono (subset_insert _ _)
  exact ⟨⟨_,ia⟩,fun x hx y hy => (via x hx).symm.trans (via y hy)⟩

theorem conn_singleton (E : Edges) (a : ℕ) : Conn E {a} := by
  refine ⟨singleton_nonempty _,fun x hx y hy => ?_⟩
  rw [mem_singleton.mp hx,mem_singleton.mp hy]
  exact .refl _ _ _

theorem Hits.mono (h : Hits E V F) (le : X ⊆ V) : Hits E X F :=
  fun H sub touch => h H (fun D hd => ⟨(sub D hd).1.trans le,(sub D hd).2⟩) touch

theorem component_sub (E : Edges) (V : Vertices) (a : ℕ) : component E V a ⊆ V :=
  closure_sub _ _

theorem component_self (E : Edges) (ha : a ∈ V) : a ∈ component E V a :=
  closure_closed ha (.inl rfl)

theorem component_step (ha : a ∈ component E V b) (hc : c ∈ V) (e : Adj E a c) :
    c ∈ component E V b :=
  closure_closed hc (.inr ⟨a,ha,e⟩)

theorem component_path (h : b ∈ component E V a) : Path E V a b := by
  apply closure_induction (p := fun b => Path E V a b) h
  rintro s sub ih t ht (rfl|⟨u,hu,e⟩)
  · exact .refl _ _ _
  · exact (ih u hu).step (sub hu) ht e

theorem Path.component (h : Path E V a b) (ha : a ∈ V) : b ∈ component E V a :=
  h.induct (component_self E ha) fun _ _ _ hv e hu => component_step hu hv e

theorem component_conn (E : Edges) (ha : a ∈ V) : Conn E (component E V a) := by
  have via (x : ℕ) (hx : x ∈ component E V a) : Path E (component E V a) a x :=
    (component_path hx).induct (p := fun u => u ∈ component E V a ∧ Path E (component E V a) a u)
      ⟨component_self E ha,.refl _ _ _⟩ (fun u _ v hv uv k =>
        ⟨component_step k.1 hv uv,k.2.step k.1 (component_step k.1 hv uv) uv⟩) |>.2
  exact ⟨⟨a,component_self E ha⟩,fun u hu v hv => (via _ hu).symm.trans (via _ hv)⟩

theorem component_eq (ha : a ∈ V) (hb : b ∈ V) (p : Path E V a b) :
    component E V a = component E V b := by
  ext x
  exact ⟨fun h => (p.symm.trans (component_path h)).component hb,
    fun h => (p.trans (component_path h)).component ha⟩

theorem comps_parts (E : Edges) (V : Vertices) : Parts V (comps E V) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro D h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact (component_conn E ha).1
  · intro D h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact component_sub _ _ _
  · exact fun {x} hx => ⟨_,mem_image_of_mem _ hx,component_self E hx⟩
  · intro D T h k x hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp k
    exact component_eq ha hb ((component_path hx).trans (component_path hy).symm)

theorem comp_conn (h : D ∈ comps E V) : Conn E D := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact component_conn E hx

theorem comp_step (h : D ∈ comps E V) (ha : a ∈ D) (hb : b ∈ V) (e : Adj E a b) :
    b ∈ D := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  exact component_step ha hb e

@[simp] theorem mem_nbhd : a ∈ nbhd E V D ↔ a ∈ V ∧ a ∉ D ∧ ∃ x ∈ D, Adj E a x := by
  simp [nbhd,and_assoc]

theorem comp_nbhd (h : D ∈ comps E (V \ S)) : nbhd E V D ⊆ S := by
  intro a ha
  obtain ⟨av,nd,x,hx,e⟩ := mem_nbhd.mp ha
  by_contra ns
  exact nd (comp_step h hx (mem_sdiff.mpr ⟨av,ns⟩) e.symm)

theorem Conn.comp (h : Conn E D) (sub : D ⊆ V) : D ∈ comps E (V \ nbhd E V D) := by
  let W := V \ nbhd E V D
  have dw : D ⊆ W := fun x hx => mem_sdiff.mpr ⟨sub hx,fun e => (mem_nbhd.mp e).2.1 hx⟩
  obtain ⟨a,ha⟩ := h.1
  apply mem_image.mpr
  refine ⟨a,dw ha,Subset.antisymm ?_ (fun x hx => ((h.2 a ha x hx).mono dw).component (dw ha))⟩
  intro x hx
  apply (component_path hx).induct (p := (· ∈ D)) ha
  intro u _ v hv e hu
  obtain ⟨vv,vn⟩ := mem_sdiff.mp hv
  exact by_contra fun nt => vn (mem_nbhd.mpr ⟨vv,nt,u,hu,e.symm⟩)

end
end Lax715214Proofs
