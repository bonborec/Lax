import Lax715214Proofs.BandBundles

namespace Lax715214Proofs.Band

open Node Finset Lax528502Proofs.SequenceRelations BandwidthBudget Lax228581.TwinWidth
open scoped Classical

variable {N : ℕ} [NeZero N] {D : Spec N} {R : Rel (Vertex N)} {ρ : Var N → Bool}

theorem mod_step {n : ℕ} (p : 0 < n) (i : ℕ) :
    (i+1)%n = i%n+1 ∨ i%n+1 = n ∧ (i+1)%n = 0 := by
  rw [← Nat.mod_add_mod]
  have := Nat.mod_lt i p
  by_cases lt : i%n+1 < n
  · exact .inl (Nat.mod_eq_of_lt lt)
  · have eq : i%n+1 = n := by omega
    exact .inr ⟨eq,by rw [eq,Nat.mod_self]⟩

theorem close_axes {n i j : ℕ} (p : 0 < n) (h : closeCells n i j) :
    Nat.dist (i/n) (j/n) ≤ 1 ∧
    (Nat.dist (i%n) (j%n) ≤ 1 ∨ i%n = 0 ∧ j%n + 1 = n ∨ j%n = 0 ∧ i%n + 1 = n) := by
  unfold closeCells Nat.dist at *
  rcases h with near|rfl|rfl
  · have a := mod_step p i
    have b := mod_step p j
    have e : i = j ∨ i+1 = j ∨ j+1 = i := by omega
    rcases e with rfl|rfl|rfl
    · omega
    · rw [Nat.succ_div]; split <;> omega
    · rw [Nat.succ_div]; split <;> omega
  · rw [Nat.add_mod_right,Nat.add_div_right _ p]; omega
  · rw [Nat.add_mod_right,Nat.add_div_right _ p]; omega

def window (i m : ℕ) : Finset ℕ := {i-1,i,i+1,i+2,0,m}
theorem window_size (i m : ℕ) : (window i m).card ≤ 6 :=
  (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
    (Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ
      ((card_insert_le ..).trans (Nat.succ_le_succ card_le_two)))))))

def rowKey (n k : ℕ) (v : Vertex N) := ((site v).val/n-k,(site v).val%n)
def colKey (n k : ℕ) (v : Vertex N) := (site v).val%n-k

theorem row_zero (n : ℕ) : By (rowKey (N := N) n 0) = By site := by
  apply rel_ext
  intro u v
  simp only [By,rowKey,Nat.sub_zero,Prod.mk.injEq]
  constructor
  · rintro ⟨d,r⟩
    exact Fin.ext ((Nat.div_add_mod _ n).symm.trans (by rw [d,r,Nat.div_add_mod]))
  · intro e; rw [e]; simp

theorem row_last (n : ℕ) : By (rowKey (N := N) n N) = By (colKey n 0) := by
  apply rel_ext
  intro u v
  have b (x : Vertex N) : (site x).val/n - N = 0 :=
    Nat.sub_eq_zero_of_le ((Nat.div_le_self _ _).trans (site x).isLt.le)
  simp [By,rowKey,colKey,b]

theorem row_stage (D : Spec N) (k : ℕ) :
    Run (Edge D) threshold (By (rowKey D.cols k)) (By (rowKey D.cols (k+1))) := by
  apply run_between (by_equiv _) (by_equiv _)
  · intro x y e
    simp only [By,rowKey,Prod.mk.injEq] at e ⊢
    omega
  intro r eq low high v
  let i := (site v).val
  let n := D.cols
  let s := window (i/n-(k+1)) 0 ×ˢ sides n (i%n)
  have size : s.card ≤ threshold := by
    rw [show s = _ from rfl,card_product]
    exact (Nat.mul_le_mul (window_size ..) (sides_small ..)).trans (by decide)
  have cover : Cap r (fun x => rowKey n k x ∈ s) s.card :=
    cap_fibers s (rowKey n k) (fun _ m => m) (fun _ _ _ _ h => low h)
  apply (cover.weaken size).support eq
  intro a b same edge
  have ident : rowKey n (k+1) v = rowKey n (k+1) a := high same
  have near := close_axes D.positive (edge_cell edge)
  simp only [rowKey,Prod.mk.injEq] at ident
  simp only [s,mem_product,window,sides,mem_insert,mem_singleton,rowKey,i,n,Nat.dist] at *
  constructor <;> omega

theorem col_stage (D : Spec N) (k : ℕ) :
    Run (Edge D) threshold (By (colKey D.cols k)) (By (colKey D.cols (k+1))) := by
  apply run_between (by_equiv _) (by_equiv _)
  · intro x y e
    unfold By colKey at *
    omega
  intro r eq low high v
  let s := window (colKey D.cols (k+1) v) (D.cols-1-k)
  have size : s.card ≤ threshold := (window_size ..).trans (by decide)
  have cover : Cap r (fun x => colKey D.cols k x ∈ s) s.card :=
    cap_fibers s (colKey D.cols k) (fun _ m => m) (fun _ _ _ _ h => low h)
  apply (cover.weaken size).support eq
  intro a b same edge
  have ident : colKey D.cols (k+1) v = colKey D.cols (k+1) a := high same
  have near := close_axes D.positive (edge_cell edge)
  simp only [s,window,mem_insert,mem_singleton,colKey,Nat.dist] at *
  omega

theorem finish (D : Spec N) :
    Run (Edge D) threshold (By site) (By (colKey D.cols D.cols)) := by
  have rows := run_stages (f := fun k => By (rowKey D.cols k)) N (fun k _ => row_stage D k)
  rw [row_zero,row_last] at rows
  exact rows.trans (run_stages (f := fun k => By (colKey D.cols k)) _ (fun k _ => col_stage D k))

theorem complete (sat : Sat D ρ) : HasTwinWidthAtMost (graph D) threshold := by
  apply Run.width ((through_cells sat).trans (finish D))
  intro a b
  simp only [By,colKey]
  have := Nat.mod_lt (site a).val D.positive
  have := Nat.mod_lt (site b).val D.positive
  omega

end Lax715214Proofs.Band
