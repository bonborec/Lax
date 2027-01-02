import Lax715214Proofs.BandGuardProgram

namespace Lax715214Proofs.Band.Poly

open Lax528502Proofs WordPrograms WordEnumeration WordLogic SatMarks
open scoped Classical

variable {X : Type} {src : X → Tape} {ts : X → List Tag} {c : Cells ts} {g : Groups ts}

abbrev Owners (ts : X → List Tag) := (x : X) → Owner (board (ts x)).total

theorem pool_mem {N : ℕ} [NeZero N] (D : Spec N) (o : Owner N) (g : Guard N) :
    g ∈ pool D o ↔ ∃ k : Fin 16384, k.val < count D o ∧ allocate o k.val = g := by
  simp only [pool,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨k,hk,e⟩
    have := (count_bound D o).1
    have s : span o ≤ 32 := by
      cases o with
      | choice t => simp only [span]; cases t.2 <;> simp [optionLen]
      | _ => simp [span]
    exact ⟨⟨k,by omega⟩,hk,e⟩
  · rintro ⟨k,hk,e⟩
    exact ⟨_,hk,e⟩

theorem pool_test (input : Input src ts) (hg : GroupVal src g) (i : Ix) (b : Bool)
    (o : Owners ts) (len : Scalar src (fun x => count (board (ts x)).spec (o x)))
    (base : Scalar src (fun x => start (o x))) (r : Scalar src (fun x => railNo (home (o x)))) :
    Predicate src (fun x => ((g x,i),b) ∈ pool (board (ts x)).spec (o x)) := by
  simp only [pool_mem]
  refine finite_test _ (fun k => ?_)
  have val : GroupVal src (ts := ts)
      (fun x => groupAt (home (o x)) (start (o x) + k.val/512)) := by
    simp only [GroupVal,groupAt,ZMod.val_natCast]
    exact remainder (add (mul r (literal _ 12000)) (add base (literal _ (k.val/512)))) (cycle_val input)
  simp only [allocate,Prod.mk.injEq]
  exact WordLogic.and (WordPrograms.compare (literal _ k.val) len)
    (WordLogic.and (WordLogic.and (group_eq val hg) (const_pred _ _)) (const_pred _ _))

theorem single_test (input : Input src ts) (hg : GroupVal src g) (hc : Address src c)
    (i : Ix) (b : Bool) (k : Fin 4) (p : Point) (e : Bool) :
    Predicate src (fun x => ((g x,i),b) ∈ pad (board (ts x)).spec (.single ((layer (c x) k,p),e))) := by
  simp only [pad,Finset.mem_union,mem_extras,Owner.single.injEq,Prod.mk.injEq]
  have term := terminal_test input hc k p
  apply WordLogic.or
  · refine pool_test input hg i b (fun x => .single ((layer (c x) k,p),e)) ?_ ?_ ?_
    · exact sub (quota_val input hc k p e) (scalar_cases term (literal _ 2) (literal _ 0))
    · simp only [start,localPos,local_layer]
      exact literal _ _
    · simp only [home,location,cell_layer]
      exact rail_val input hc e
  · exact WordLogic.and (seed_test input hg i) (WordLogic.and term (const_pred _ _))

theorem shared_test (input : Input src ts) (hg : GroupVal src g) (hc : Address src c)
    (i : Ix) (b : Bool) (k : Fin 4) (p : Point) :
    Predicate src (fun x => ((g x,i),b) ∈ pad (board (ts x)).spec (.shared (layer (c x) k,p))) := by
  simp only [pad,Finset.mem_union,extras,Finset.notMem_empty,or_false]
  refine pool_test input hg i b (fun x => .shared (layer (c x) k,p)) ?_ ?_ ?_
  · simp only [count,amount,bonus,Nat.sub_zero]
    exact scalar_cases (WordLogic.eq (layer_val hc k) (literal _ 0)) (literal _ 26) (literal _ 0)
  · simp only [start,localPos,local_layer]
    exact literal _ _
  · simp only [home,location,cell_layer]
    exact rail_val input hc false

theorem choice_test (input : Input src ts) (hg : GroupVal src g) (hc : Address src c)
    (i : Ix) (b e f : Bool) (v : Option Bool) :
    Predicate src (fun x => ((g x,i),b) ∈ pad (board (ts x)).spec (.choice (((c x,e),f),v))) := by
  simp only [pad,Finset.mem_union,extras,Finset.notMem_empty,or_false]
  refine pool_test input hg i b (fun x => .choice (((c x,e),f),v)) ?_ ?_ (rail_val input hc e)
  · simp only [count,amount,bonus,Nat.sub_zero]
    exact literal _ _
  · simp only [start]
    exact literal _ _

end Lax715214Proofs.Band.Poly
