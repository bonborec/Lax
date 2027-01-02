import Lax715214Proofs.BandFields
import Lax528502Proofs.QueryArithmetic

namespace Lax715214Proofs.Band.Check.Test

open Lax528502Proofs.FiniteQueries Lax528502Proofs.QueryArithmetic
open Lax528502Proofs.SequenceRelations
open Lax528502Proofs.ColoringFields (field)

private abbrev v := Expr.var
private abbrev eqn := Formula.eq
private abbrev lt := Formula.lt
private def le (a b : Expr) := (lt b a).neg
private def f (i : Expr) := Expr.read i / 2
private def n := f 0
private def w := 1+n*n
private def m := f (w+1)
private def edgeVal (a b : Expr) := f (1+(a*n+b))
private def dataVal (i a b : Expr) := f (w+1+(1+(i*(n*n)+(a*n+b))))
private def shade (b : Expr) := dataVal (v "i") (v "a") b / 2
private def adj (a b : Expr) := eqn (edgeVal a b) 1
private def rel (i a b : Expr) := lt (2*(dataVal i a b / 2)) (dataVal i a b)
local infixr:38 " ⋏ " => Formula.and
local infixr:32 " ⋎ " => disj

private def verts (p : Formula) := all "x" n (all "y" n p)
private def frames (p : Formula) := all "i" (m+1) p
private def direction (g : Formula) := Formula.existsBelow "u" n (Formula.existsBelow "v" n g)
private def crossing (present : Bool) (b : Expr) :=
  direction (rel (v "i") (v "u") (v "a") ⋏ rel (v "i") (v "v") b ⋏
    (if present then adj (v "u") (v "v") else (adj (v "u") (v "v")).neg))
private def red (b : Expr) := (rel (v "i") (v "a") b).neg ⋏ crossing false b ⋏ crossing true b
private def mergesTest := all "i" m (Formula.existsBelow "a" n (Formula.existsBelow "b" n
  ((rel (v "i") (v "a") (v "b")).neg ⋏ verts (iffQ (rel (v "i"+1) (v "x") (v "y"))
    (rel (v "i") (v "x") (v "y") ⋎
      ((rel (v "i") (v "x") (v "a") ⋎ rel (v "i") (v "x") (v "b")) ⋏
       (rel (v "i") (v "y") (v "a") ⋎ rel (v "i") (v "y") (v "b"))))))))

private def labelTest := frames (all "a" n
  (all "x" n (imp (red (v "x")) (lt (shade (v "x")) 16383)) ⋏
   verts (imp (red (v "x")) (imp (red (v "y"))
     (imp (eqn (shade (v "x")) (shade (v "y"))) (rel (v "i") (v "x") (v "y")))))))

private def dist (x y : Expr) := (x-y)+(y-x)

def test :=
  le n .len ⋏ le (m+1) .len ⋏ lt w .len ⋏ eqn (.read w) 0 ⋏
  verts (le (edgeVal (v "x") (v "y")) 1) ⋏ all "x" n (adj (v "x") (v "x")).neg ⋏
  verts (imp (adj (v "x") (v "y")) (adj (v "y") (v "x"))) ⋏
  verts (imp (adj (v "x") (v "y")) (le (dist (v "x") (v "y")) 600000000)) ⋏
  verts (iffQ (rel 0 (v "x") (v "y")) (eqn (v "x") (v "y"))) ⋏
  verts (rel m (v "x") (v "y")) ⋏ mergesTest ⋏ labelTest

variable (xs : List ℕ)
@[local simp] private theorem eq_val (a b : Expr) (ρ : Val) : holds xs ρ (eqn a b) ↔ val xs ρ a=val xs ρ b := Iff.rfl
@[local simp] private theorem lt_val (a b : Expr) (ρ : Val) : holds xs ρ (lt a b) ↔ val xs ρ a<val xs ρ b := Iff.rfl
@[local simp] private theorem le_val (a b : Expr) (ρ : Val) : holds xs ρ (le a b) ↔ val xs ρ a≤val xs ρ b := by simp [le]
@[local simp] private theorem n_val (ρ : Val) : val xs ρ n = order xs := rfl
@[local simp] private theorem m_val (ρ : Val) : val xs ρ m = steps xs := rfl
@[local simp] private theorem w_val (ρ : Val) : val xs ρ w = stop xs := rfl
@[local simp] private theorem edge_val (a b : Expr) (ρ : Val) : val xs ρ (edgeVal a b) = edge xs (val xs ρ a) (val xs ρ b) := rfl
@[local simp] private theorem rel_val (i a b : Expr) (ρ : Val) : holds xs ρ (rel i a b) ↔
    2 * label xs (val xs ρ i) (val xs ρ a) (val xs ρ b) < datum xs (val xs ρ i) (val xs ρ a) (val xs ρ b) := Iff.rfl
@[local simp] private theorem shade_val (a : Expr) (ρ : Val) :
    val xs ρ (shade a) = label xs (ρ "i") (ρ "a") (val xs ρ a) := rfl
@[local simp] private theorem dist_val (a b : Expr) (ρ : Val) :
    val xs ρ (dist a b) = Nat.dist (val xs ρ a) (val xs ρ b) := rfl

private theorem forall_vertices (s : String) (p : Formula) (ρ : Val) (hn : order xs ≤ xs.length) :
    holds xs ρ (all s n p) ↔ ∀ a : Vertex xs, holds xs (assign ρ s a.val) p := by
  rw [true_all,n_val,min_eq_left hn]
  exact ⟨fun h a => h _ a.isLt,fun h j hj => h ⟨j,hj⟩⟩

private theorem exists_vertex (s : String) (p : Formula) (ρ : Val) (hn : order xs ≤ xs.length) :
    holds xs ρ (.existsBelow s n p) ↔ ∃ a : Vertex xs, holds xs (assign ρ s a.val) p := by
  rw [holds,n_val,min_eq_left hn]
  exact ⟨fun ⟨j,hj,h⟩ => ⟨⟨j,hj⟩,h⟩,fun ⟨a,h⟩ => ⟨a,a.isLt,h⟩⟩

private theorem all_frames (p : Formula) (ρ : Val) (hm : steps xs+1 ≤ xs.length) :
    holds xs ρ (frames p) ↔ ∀ i ≤ steps xs, holds xs (assign ρ "i" i) p := by
  rw [frames,true_all,add_value,m_val,numeral_value,min_eq_left hm]
  simp

set_option maxRecDepth 4096 in
private theorem merges_spec (ρ : Val) (hn : order xs ≤ xs.length) (hm : steps xs+1 ≤ xs.length) :
    holds xs ρ mergesTest ↔ ∀ i < steps xs, merges (part xs i) (part xs (i+1)) := by
  have sm : steps xs ≤ xs.length := by omega
  simp (config := {decide := true}) only [mergesTest,true_all,m_val,min_eq_left sm,exists_vertex xs _ _ _ hn,
    and_value,neg_value,verts,forall_vertices xs _ _ _ hn,Lax528502Proofs.FiniteQueries.true_iff,true_disj,
    rel_val,variable_value,add_value,numeral_value,assign,↓reduceIte,merges,same,joined,part,v]

set_option maxRecDepth 4096 in
private theorem labels_spec (ρ : Val) (hn : order xs ≤ xs.length) (hm : steps xs+1 ≤ xs.length) :
    holds xs ρ labelTest ↔ ∀ i ≤ steps xs, ∀ a,
      Labels (edges xs) (part xs i) a (fun b => label xs i a b) 16383 := by
  simp (config := {decide := true, implicitDefEqProofs := false}) only [labelTest,all_frames xs _ _ hm,verts,forall_vertices xs _ _ _ hn,
    true_imp,red,and_value,neg_value,crossing,direction,exists_vertex xs _ _ _ hn,adj,rel_val,eq_val,lt_val,
    edge_val,shade_val,v,variable_value,numeral_value,assign,↓reduceIte,Labels,mixed,edges,part]

theorem correct (ρ : Val) : holds xs ρ test ↔ Valid xs := by
  simp (config := {implicitDefEqProofs := false}) only [test,and_value,le_val,n_val,length_value,add_value,m_val,numeral_value]
  by_cases hn : order xs ≤ xs.length
  · by_cases hm : steps xs+1 ≤ xs.length
    · simp (config := {decide := true, implicitDefEqProofs := false}) only [hn,hm,true_and,eq_val,lt_val,length_value,
        w_val,numeral_value,read_value,verts,forall_vertices xs _ _ _ hn,le_val,edge_val,dist_val,
        true_imp,Lax528502Proofs.FiniteQueries.true_iff,neg_value,adj,rel_val,v,variable_value,m_val,assign,↓reduceIte,
        merges_spec xs _ hn hm,labels_spec xs _ hn hm,Fin.val_inj]
      exact ⟨fun ⟨a,b,c,d,e,f,g,h,i,j⟩ => ⟨hn,hm,a,b,c,d,e,f,g,h,i,j⟩,
        fun h => ⟨h.inside,h.delimiter,h.bits,h.irref,h.symm,h.layout,h.start,h.finish,h.next,h.bound⟩⟩
    · simp only [hm,and_false,false_and]
      exact iff_of_false (by tauto) (fun h => hm h.stages)
  · simp only [hn,false_and]
    exact iff_of_false id (fun h => hn h.size)

end Lax715214Proofs.Band.Check.Test
