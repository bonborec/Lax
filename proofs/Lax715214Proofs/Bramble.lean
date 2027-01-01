import Lax715214Proofs.Input
import Lax715214Proofs.Connected

/-! Every bramble is hit by one bag. Orient each tree node missing a
member toward that member. In a finite tree some edge is chosen twice.
Deleting it would separate two touching members. -/

namespace Lax715214Proofs
open Finset Classical SimpleGraph Lax228581.Treewidth
noncomputable section

variable {α : Type} {T : SimpleGraph α} {E : Edges} {V : Vertices}

theorem first_edge (t : T.IsTree) {i x : α} (ne : i ≠ x) :
    ∃ j, T.Adj i j ∧ (T.deleteEdges {s(i,j)}).Reachable j x := by
  obtain ⟨p,hp⟩ := t.connected.exists_isPath i x
  cases p with
  | nil => exact False.elim (ne rfl)
  | cons h q =>
    exact ⟨_,h,(q.toDeleteEdge _ ((Walk.isTrail_cons _ _).mp hp.isTrail).2).reachable⟩

theorem facing [Fintype α] (t : T.IsTree) (f : α → α) (hf : ∀ i, T.Adj i (f i)) :
    ∃ i j, f i = j ∧ f j = i := by
  have lt : T.edgeFinset.card < (univ : Finset α).card := by
    rw [card_univ,← t.card_edgeFinset]
    exact Nat.lt_succ_self _
  obtain ⟨i,_,j,_,ne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun x => s(x,f x)) lt (fun x _ => mem_edgeFinset.mpr (hf x))
  rcases Sym2.eq_iff.mp he with h|h
  · exact False.elim (ne h.1)
  exact ⟨i,j,h.2,h.1.symm⟩

theorem avoid_node (T : SimpleGraph α) (P : α → Prop) (h : (T.induce {x | P x}).Connected)
    {i a b : α} (j : α) (hi : ¬P i) (ha : P a) (hb : P b) :
    (T.deleteEdges {s(i,j)}).Reachable a b := by
  let f : T.induce {x | P x} →g T.deleteEdges {s(i,j)} := ⟨Subtype.val, by
    intro x y e
    refine deleteEdges_adj.mpr ⟨e,?_⟩
    intro eq
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp eq) with h|h
    · exact hi (h.1 ▸ (show P x.val from x.property))
    · exact hi (h.2 ▸ (show P y.val from y.property))⟩
  exact (h.preconnected ⟨a,ha⟩ ⟨b,hb⟩).map f

theorem tree_hits [Fintype α] (t : T.IsTree) (bag : α → Vertices)
    (has : ∀ x ∈ V, ∃ i, x ∈ bag i)
    (edge : ∀ x ∈ V, ∀ y ∈ V, Adj E x y → ∃ i, x ∈ bag i ∧ y ∈ bag i)
    (conn : ∀ x ∈ V, (T.induce {i | x ∈ bag i}).Connected) :
    Hits E V (univ.image bag) := by
  intro F sub touch
  by_contra no
  have miss (i : α) : ∃ D ∈ F, ∀ x ∈ D, x ∉ bag i := by
    have : ¬∀ D ∈ F, (D ∩ bag i).Nonempty := fun h => no ⟨bag i,mem_image_of_mem bag (mem_univ i),h⟩
    simp only [not_forall,exists_prop] at this
    obtain ⟨D,hd,k⟩ := this
    exact ⟨D,hd,fun x hx hm => k ⟨x,mem_inter.mpr ⟨hx,hm⟩⟩⟩
  choose D hd md using miss
  have orient (i : α) : ∃ j, T.Adj i j ∧
      ∀ x ∈ D i, ∀ a, x ∈ bag a → (T.deleteEdges {s(i,j)}).Reachable j a := by
    obtain ⟨dV,cd⟩ := sub _ (hd i)
    obtain ⟨x,hx⟩ := cd.1
    obtain ⟨b,hb⟩ := has x (dV hx)
    obtain ⟨j,e,r⟩ := first_edge t (show i ≠ b from fun eq => md i x hx (eq.symm ▸ hb))
    refine ⟨j,e,fun y hy => ?_⟩
    apply (cd.2 _ hx _ hy).induct
      (p := fun v => ∀ a, v ∈ bag a → (T.deleteEdges {s(i,j)}).Reachable j a)
    · exact fun a ha => r.trans (avoid_node _ _ (conn x (dV hx)) j (md i x hx) hb ha)
    intro u hu v hv uv ih a ha
    obtain ⟨c,uc,vc⟩ := edge _ (dV hu) _ (dV hv) uv
    exact (ih c uc).trans (avoid_node _ _ (conn v (dV hv)) j (md i v hv) vc ha)
  choose f hf rf using orient
  obtain ⟨i,j,ij,ji⟩ := facing t f hf
  obtain ⟨x,hx,y,hy,xy⟩ := touch _ (hd i) _ (hd j)
  have xv := (sub _ (hd i)).1 hx
  have yv := (sub _ (hd j)).1 hy
  obtain ⟨c,xc,yc⟩ : ∃ a, x ∈ bag a ∧ y ∈ bag a := by
    rcases xy with rfl | e
    · obtain ⟨a,h⟩ := has x xv
      exact ⟨a,h,h⟩
    exact edge _ xv _ yv e
  have u := rf i x hx c xc
  have v := rf j y hy c yc
  have a := hf i
  rw [ij] at u a
  rw [ji,Sym2.eq_swap] at v
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp t.isAcyclic a) (v.trans u.symm)

theorem Instance.hits_make {n m k : ℕ} (G : SimpleGraph (Fin n)) (D : TreeDecomposition G)
    (ord : Fin m ≃ D.Node) (sz : m ≤ n + 1) (wd : ∀ i, (D.bag i).card ≤ k+1) :
    Hits (make G D ord sz wd).edges (range n) (make G D ord sz wd).bags := by
  let := D.nodeFintype
  let b := fun i => (D.bag i).map Fin.valEmbedding
  have be (a : Fin n) (i : D.Node) : a.val ∈ b i ↔ a ∈ D.bag i := by
    exact mem_map' Fin.valEmbedding
  have eq : (make G D ord sz wd).bags = univ.image b := by
    rw [bag_family]
    ext X
    simp only [mem_image,mem_univ,true_and]
    exact ⟨fun ⟨i,h⟩ => ⟨ord i,h⟩,fun ⟨i,h⟩ => ⟨ord.symm i,by rw [ord.apply_symm_apply]; exact h⟩⟩
  rw [eq]
  apply tree_hits D.isTree
  · intro x hx
    let a : Fin n := ⟨x,mem_range.mp hx⟩
    obtain ⟨i,h⟩ := D.vertex_mem_bag a
    exact ⟨i,(be a i).mpr h⟩
  · intro x hx y hy e
    let a : Fin n := ⟨x,mem_range.mp hx⟩
    let c : Fin n := ⟨y,mem_range.mp hy⟩
    obtain ⟨i,h,l⟩ := D.edge_mem_bag ((numbers G D ord sz wd a c).mp e)
    exact ⟨i,(be a i).mpr h,(be c i).mpr l⟩
  · intro x hx
    let a : Fin n := ⟨x,mem_range.mp hx⟩
    have e : {i | x ∈ b i} = {i | a ∈ D.bag i} := Set.ext (be a)
    rw [e]
    exact D.bag_indices_connected a

theorem Instance.hits (s : Instance) : Hits s.edges (range s.n) s.bags := by
  obtain ⟨n,m,k,w,sz,G,D,ord,wd,rfl⟩ := s
  exact hits_make G D ord sz wd

theorem Instance.bag_card (s : Instance) : ∀ B ∈ s.bags, B.card ≤ s.k + 1 := by
  obtain ⟨n,m,k,w,sz,G,D,ord,wd,rfl⟩ := s
  change ∀ B ∈ (make G D ord sz wd).bags, B.card ≤ k + 1
  rw [bag_family]
  intro B h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  rw [card_map]
  exact wd _

end
end Lax715214Proofs
