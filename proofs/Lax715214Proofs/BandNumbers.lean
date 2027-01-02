import Lax715214Proofs.BandRank
import Lax715214Proofs.BandAssembly
import Lax715214.BandwidthHardness

namespace Lax715214Proofs.Band

open Node Lax715214.BandwidthHardness Lax228581.TwinWidth
open scoped Classical

variable {N : ℕ}

/-- Offsets within one rail. The two unused triples on a B rail give
every rail exactly the same number of vertices. -/
abbrev Kind := (Fin 4 × Point) ⊕ ((Bool × Option Bool) ⊕ (Fin 12000 × Ix × Bool))

def blockSize : ℕ := 98304682
def order (N : ℕ) := 2*N*blockSize

theorem kinds : Fintype.card Kind = blockSize := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_prod,points,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_prod,indices,Fintype.card_bool,Fintype.card_option,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_fin]
  rfl

noncomputable def offset : Kind ≃ Fin blockSize := Fintype.equivFinOfCardEq kinds

def atRail (r : Rail N) : Kind → Vertex N
  | .inl (k,p) => sig ((layer r.1 k,p),r.2)
  | .inr (.inl (b,v)) => tri ((r,b),v)
  | .inr (.inr (j,x,b)) => gd ((groupAt r j,x),b)

def kind : Vertex N → Kind
  | sig ((i,p),_) => .inl (localLayer i,p)
  | tri ((_,b),v) => .inr (.inl (b,v))
  | gd ((g,x),b) => .inr (.inr (⟨g.val%12000,by omega⟩,x,b))

variable [NeZero N]

@[simp] theorem rail_at (r : Rail N) (k : Kind) : rail (atRail r k) = r := by
  rcases k with ⟨i,p⟩ | ⟨b,v⟩ | ⟨j,x,b⟩
  · simp [rail,atRail,location]
  · rfl
  · exact groupRail_at _ j.isLt

omit [NeZero N] in
@[simp] theorem kind_at (r : Rail N) (k : Kind) : kind (atRail r k) = k := by
  rcases k with ⟨i,p⟩ | ⟨b,v⟩ | ⟨j,x,b⟩
  · simp [kind,atRail]
  · rfl
  · simp only [kind,atRail,groupAt_val _ j.isLt,Sum.inr.injEq,Prod.mk.injEq,Fin.ext_iff]
    exact ⟨by omega,trivial⟩

@[simp] theorem at_rail (v : Vertex N) : atRail (rail v) (kind v) = v := by
  cases v <;> simp [kind,rail,atRail,location]

def coordinates : Vertex N ≃ Rail N × Kind where
  toFun v := (rail v,kind v)
  invFun x := atRail x.1 x.2
  left_inv := at_rail
  right_inv _ := Prod.ext (rail_at ..) (kind_at ..)

noncomputable def number (n : ℕ) : Vertex N ≃ Fin (order N) :=
  (coordinates.trans ((rankEquiv n).prodCongr offset)).trans finProdFinEquiv

theorem number_val (n : ℕ) (v : Vertex N) :
    (number n v).val = (offset (kind v)).val + blockSize * rank n (rail v) := rfl

theorem number_at (n : ℕ) (r : Rail N) (k : Kind) :
    (number n (atRail r k)).val = (offset k).val + blockSize * rank n r := by
  rw [number_val,kind_at,rail_at]

noncomputable def ordered (D : Spec N) : SimpleGraph (Fin (order N)) :=
  (graph D).comap (number D.cols).symm

theorem bandwidth (D : Spec N) : LayoutHasBandwidthAtMost (ordered D) 600000000 := by
  intro i j
  obtain ⟨a,rfl⟩ := (number (N := N) D.cols).surjective i
  obtain ⟨b,rfl⟩ := (number (N := N) D.cols).surjective j
  intro e
  change Edge D ((number D.cols).symm _) ((number D.cols).symm _) at e
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at e
  have h := rank_dist _ (edge_place e)
  rw [number_val,number_val]
  have ha := (offset (kind a)).isLt
  have hb := (offset (kind b)).isLt
  simp only [blockSize,Nat.dist] at *
  omega

end Lax715214Proofs.Band
