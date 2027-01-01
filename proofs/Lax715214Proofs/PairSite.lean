import Lax715214Proofs.Allowance

namespace Lax715214Proofs
open Finset Classical
noncomputable section

variable {E : Edges} {V W X Y Z U A B M D T S : Vertices} {P Q L K : Family}
    {H : History E V} {i j : ℕ}

structure PairSite (H : History E V) (W D : Vertices) (i j : ℕ)
    (X Y S A B T : Vertices) : Prop where
  le : i ≤ j
  start : Corridor E W (H.part i) X Y S
  stop : Corridor E W (H.part j) A B T
  only : Only E (H.part j) B A
  xa : X ⊆ A
  yb : Y ⊆ B
  st : S ⊆ T
  dx : Disjoint D X
  dy : Disjoint D Y
  cover : D ⊆ A ∪ B
  clean : ∀ Z ∈ H.part i, (D ∩ Z).Nonempty → ¬ Red E S Z
  allowance : Only E (H.part j) T A ∨
    ∀ r < j, ∀ Z ∈ H.part r, (D ∩ Z).Nonempty → ¬ Red E S Z

theorem Corridor.site (h : Corridor E W (H.part i) X Y S) (wv : W ⊆ V)
    (sep : Separated W (H.part j)) (le : i ≤ j)
    (a : A ∈ H.part j) (b : B ∈ H.part j) (ab : A ≠ B) (xa : X ⊆ A) (yb : Y ⊆ B)
    (d : D ∈ comps E W) (dx : Disjoint D X) (dy : Disjoint D Y)
    (da : (D ∩ A).Nonempty) (db : (D ∩ B).Nonempty)
    (clean : ∀ Z ∈ H.part i, (D ∩ Z).Nonempty → ¬ Red E S Z) :
    ∃ r ≤ j, ∃ U Z R, PairSite H W D i r X Y S U Z R := by
  obtain ⟨x,hx⟩ := (H.parts i).ne h.left
  rw [← (H.parts i).block_eq h.left hx] at dx
  have yes : (D ∩ block (H.part j) x).Nonempty := by
    rwa [(H.parts j).block_eq a (xa hx)]
  obtain ⟨r,l,k,pre,post⟩ := first_contact H le dx yes
  rw [(H.parts i).block_eq h.left hx] at dx
  let R := block (H.part r) x
  let U := block (H.part (r+1)) x
  have xv := (H.parts i).sub h.left hx
  have m : R ∈ H.part r := (H.parts r).has xv
  have u : U ∈ H.part (r+1) := (H.parts _).has xv
  have xr : X ⊆ R := (H.refines l).to (H.parts r) h.left m hx ((H.parts r).mem xv)
  have ru : R ⊆ U := (H.refines (Nat.le_succ r)).block (H.parts _) (H.parts _) xv
  have ua : U ⊆ A := (H.refines k).to (H.parts j) u a ((H.parts _).mem xv) (xa hx)
  obtain ⟨Z,z,yz⟩ := H.refines l h.right
  obtain ⟨C,c,zc⟩ := H.refines (Nat.le_succ r) z
  obtain ⟨y,hy⟩ := (H.parts i).ne h.right
  have cb := (H.refines k).to (H.parts j) c b (zc (yz hy)) (yb hy)
  have uc : U ≠ C := fun eq => ab ((H.parts j).unique a b (ua (ru (xr hx)))
    (cb (eq ▸ ru (xr hx))))
  have rz : R ≠ Z := fun eq => uc ((H.parts _).unique u c (ru (xr hx)) (zc (eq ▸ xr hx)))
  obtain ⟨N,n,sn⟩ := H.refines l h.station
  obtain ⟨G,g,ng⟩ := H.refines (Nat.le_succ r) n
  have v := sep.earlier (H.refines k)
  have v' := v.earlier (H.refines (Nat.le_succ r))
  have before := h.grow v' m z n rz xr yz sn (H.parts i)
  have nd : ¬ D ⊆ U := by
    obtain ⟨_,q⟩ := db
    exact fun sub => ab ((H.parts j).unique a b (ua (sub (mem_inter.mp q).1)) (mem_inter.mp q).2)
  obtain ⟨rfl,rfl,only,cover⟩ := before.contact (H.parts r) (H.width r) wv v (H.width _)
    d (H.move r) u ru c zc uc g ng pre post nd
  have stop := before.grow v u c g uc ru zc ng (H.parts r)
  refine ⟨_,k,_,_,_,l.trans (Nat.le_succ r),h,stop,only,xr.trans ru,yz,sn,dx,dy,cover,clean,?_⟩
  by_cases busy : Only E (H.part (r+1)) G U
  · exact .inl busy
  right
  have hom : ¬ Red E G C := fun red => stop.xs.symm
    (only (mem_redSet.mpr ⟨g,stop.ys.symm,red.symm⟩))
  change Disjoint D R at pre
  change (D ∩ U).Nonempty at post
  have ne : R ≠ U := by
    obtain ⟨_,q⟩ := post
    exact fun e => disjoint_left.mp pre (mem_inter.mp q).1 (e.symm ▸ (mem_inter.mp q).2)
  obtain ⟨F,f,rf,eq,join⟩ := (H.move r).absorb (H.parts r) m u ru ne
  rw [eq,join] at busy
  rw [join] at cover
  have free := before.allowance (H.parts r) (H.width r) v' ((comps_parts _ _).sub d)
    f rf hom pre cover busy
  exact fun _ t => no_earlier_slot (H.refines (Nat.le_of_lt_succ t)) sn free

theorem partial_alternative (H : History E V) (wv : W ⊆ V) (sep : Separated W (H.part j))
    (l : L ⊆ comps E W) (x : X ∈ H.part j) (many : 1000 ≤ (partials L X).card) :
    (∃ i ≤ j, SimpleSite H W L i) ∨
    (∃ r ≤ j, ∃ i, ∃ D ∈ L, ∃ U Z R A B T, PairSite H W D i r U Z R A B T) := by
  by_cases a : ∃ i ≤ j, SimpleSite H W L i
  · exact .inl a
  push Not at a
  obtain ⟨r,m,F,f,k,⟨A,B,T,b⟩,i,n,G,g,u,⟨U,Z,R,c⟩,small⟩ :=
    two_scales H wv sep l x many a
  have sr := sep.earlier (H.refines m)
  have si := sr.earlier (H.refines n)
  have h := c.corridor si (g.trans (f.trans l)) (by omega)
  obtain ⟨M,q⟩ := card_pos.mp (show 0 < G.card by omega)
  obtain ⟨ua,zb,_⟩ := c.align (H.parts r) (H.width r) sr (H.refines n)
    (f.trans l) (by omega) b q (g q)
  obtain ⟨D,d,dx,dy,v⟩ := c.donor (H.width i) F k small
  have clean : ∀ Y ∈ H.part i, (D ∩ Y).Nonempty → ¬ Red E R Y := by
    rintro Y y ⟨z,t⟩ red
    have wz := (comps_parts _ _).sub (l (f d)) (mem_inter.mp t).1
    have yw := si y (mem_inter.mp t).2 wz
    have ne : Y ≠ R := fun e => h.out (e ▸ yw)
    exact disjoint_left.mp (v _ (mem_redSet.mpr ⟨y,ne,red⟩)) (mem_inter.mp t).1 (mem_inter.mp t).2
  have e := b.shared.2.2.2 _ d
  obtain ⟨t,z,w,s,o,p⟩ := h.site wv sr n b.shared.1 b.shared.2.1 b.shared.2.2.1 ua zb
    (l (f d)) dx dy e.left e.symm.left clean
  exact .inr ⟨t,z.trans m,i,D,f d,U,Z,R,w,s,o,p⟩

end
end Lax715214Proofs
