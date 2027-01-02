import Lax715214Proofs.BandFields
import Lax528502Proofs.CertificateLength

namespace Lax715214Proofs.Band.Check

open Lax228581.TwinWidth Lax715214.BandwidthHardness
open Lax528502Proofs.SequenceRelations Lax528502Proofs.CertificateTape
open Lax528502Proofs.ColoringFields (field pack_length raw_entry boundary certificate_entry)
open Lax528502Proofs.MatrixRead Lax528502Proofs.PartitionStages Lax528502Proofs.CertificateLength
open Lax528502.ContractionInput
open Lax528502.ColoringInstances (binary)
open scoped Classical

variable {n m : ℕ}

noncomputable def words (m : ℕ) (f : ℕ → Fin n → Fin n → ℕ) : List ℕ :=
  m :: (List.range (m+1)).flatMap fun i =>
    (List.finRange n).flatMap fun a => List.ofFn (f i a)

theorem words_size (m : ℕ) (f : ℕ → Fin n → Fin n → ℕ) :
    (words m f).length = (m+1)*(n*n)+1 := by
  simp only [words,List.length_cons]
  rw [flat_length _ _ (n*n) (by
    intro i _
    rw [flat_length _ _ n (by simp)]
    simp),List.length_range]

theorem words_get (m : ℕ) (f : ℕ → Fin n → Fin n → ℕ) (i : ℕ) (hi : i ≤ m) (a b : Fin n) :
    (words m f).getD (1 + (i*(n*n) + (a.val*n + b.val))) 0 = f i a b := by
  rw [Nat.add_comm 1,words,List.getD_cons_succ]
  rw [flat_get _ _ (n*n) (by
    intro i _
    rw [flat_length _ _ n (by simp)]
    simp) i _ (by simp [hi]) (cell_lt a b)]
  rw [flat_get _ _ n (by simp) a.val b.val (by simp) b.isLt]
  simp [List.getD_eq_getElem?_getD]

theorem words_bound (m : ℕ) (f : ℕ → Fin n → Fin n → ℕ)
    (small : ∀ i ≤ m, ∀ a b, f i a b < 32766) :
    (binary (words m f)).length ≤ 2*(((m+1)*(n*n)+1)*(m+32766+1)) := by
  rw [← words_size m f]
  apply binary_upper
  intro v hv
  simp only [words,List.mem_cons,List.mem_flatMap,List.mem_range,List.mem_ofFn] at hv
  rcases hv with rfl | ⟨i,hi,a,_,b,rfl⟩
  · omega
  · have := small i (by omega) a b
    omega

variable (G : SimpleGraph (Fin n)) (S : PartitionSequence G 16383)

theorem checked (w : List ℕ) (dim : order w = n)
    (num : steps w = S.stepCount)
    (size : order w ≤ w.length) (stages : steps w + 1 ≤ w.length)
    (inside : stop w < w.length) (del : w.getD (stop w) 0 = 0)
    (band : LayoutHasBandwidthAtMost G 600000000)
    (adj : ∀ a b : Fin n, edge w a b = if G.Adj a b then 1 else 0)
    (f : ℕ → Fin n → Fin n → ℕ)
    (lab : ∀ i ≤ S.stepCount, ∀ a, Labels G.Adj (within (S.partition i)) a (f i a) 16383)
    (data : ∀ i ≤ S.stepCount, ∀ a b : Fin n,
      datum w i a b = 2 * f i a b + if within (S.partition i) a b then 1 else 0) : Valid w := by
  subst n
  have ae : edges w = G.Adj := rel_ext fun x y => by simp [edges,adj]
  have code (i) (hi : i ≤ S.stepCount) (a b : Vertex w) : label w i a b = f i a b := by
    rw [label,data i hi]
    split <;> omega
  have re (i) (hi : i ≤ S.stepCount) : part w i = within (S.partition i) := by
    apply rel_ext
    intro a b
    rw [part,code i hi,data i hi]
    by_cases h : within (S.partition i) a b <;> simp [h]
  have seq := series_of G S
  refine ⟨size,stages,inside,del,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b
    rw [adj]
    split <;> decide
  · rw [ae]; exact fun a => G.loopless.irrefl _
  · rw [ae]; exact fun a b h => h.symm
  · rw [ae]; exact band
  · rw [re 0 (Nat.zero_le _)]; exact seq.starts
  · rw [num,re _ le_rfl]; exact seq.ends
  · rw [num]
    intro i hi
    rw [re i hi.le,re (i+1) hi]
    exact seq.steps i hi
  · rw [num,ae]
    intro i hi a
    simp only [re i hi,code i hi]
    exact lab i hi a

theorem complete (band : LayoutHasBandwidthAtMost G 600000000)
    (S : PartitionSequence G 16383) :
    ∃ ys : List ℕ, (binary ys).length ≤ 2*(((S.stepCount+1)*(n*n)+1)*(S.stepCount+32766+1)) ∧
      Valid (pack (graph (Equiv.refl _) G) ys) := by
  have seq := series_of G S
  have chooseLabel (i) (hi : i ≤ S.stepCount) (a : Fin n) :=
    labels_exist a (within_equiv (stages S hi)) (seq.degrees i hi) (by decide)
  choose! f small lab using chooseLabel
  let c (i : ℕ) (a b : Fin n) :=
    2 * f i a b + if within (S.partition i) a b then 1 else 0
  let xs := graph (Equiv.refl _) G
  let ys := words S.stepCount c
  let w := pack xs ys
  have rawLen : xs.length = 1+n*n := by simp [xs,graph,matrix_length,Nat.add_comm]
  have certLen : ys.length = (S.stepCount+1)*(n*n)+1 := words_size ..
  have length : w.length = xs.length + 1 + ys.length := pack_length ..
  have dim : order w = n := raw_entry xs ys 0 (by omega)
  have st : stop w = xs.length := by rw [stop,dim,rawLen]
  have num : steps w = S.stepCount := by
    rw [steps,st,show xs.length+1 = xs.length+1+0 from rfl,certificate_entry _ _ _ (by omega)]
    rfl
  have mn : S.stepCount ≤ n := by
    have := stage_count S (i := S.stepCount) le_rfl
    rw [Fintype.card_fin] at this
    omega
  have nne := Nat.le_mul_self n
  refine ⟨ys,words_bound _ c (fun i hi a b => by
    have := small i hi a b; unfold c; split <;> omega),?_⟩
  refine checked G S w dim num (by omega) (by omega) (by omega)
    ((boundary xs ys _ (by change stop w < w.length; omega)).mpr st) band ?_ f lab ?_
  · intro a b
    rw [edge,dim,raw_entry _ _ _ (by have := cell_lt a b; omega),Nat.add_comm 1]
    exact matrix_get G.Adj a b
  · intro i hi a b
    have bound := Nat.mul_le_mul_right (n*n) (Nat.succ_le_succ hi)
    rw [Nat.succ_mul i] at bound
    change i * (n*n) + n*n ≤ (S.stepCount+1)*(n*n) at bound
    rw [datum,st,dim,certificate_entry _ _ _ (by have := cell_lt a b; omega)]
    exact words_get _ c i hi a b

end Lax715214Proofs.Band.Check
