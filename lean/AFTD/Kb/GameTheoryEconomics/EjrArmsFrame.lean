import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBatchPeak
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidNearQuota
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive

/-!
# ejr_arms_frame

Topic: social_choice   Node: bfbac1dc5bb2

Provenance: helper lemma. OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. Carve out the seeds and the fresh union successively, keeping a common set of four fresh voters outside the cores.

Take t≥11, n=3t², a=3, and a four-demand system. There are two disjoint fresh cores X,Y of size t² each. H,K extend X,Y respectively by five fresh voters each with four shared, and by t−5 private seeds each. The other demands extend X and Y by the same t further seeds Z. Such a configuration exists in a set of 2t²+3t−4 voters in the electorate.
-/

namespace EJRArms
open Finset EJRBatch EJRThree EJRPrepaid
set_option maxHeartbeats 1800000
variable {n t : ℕ}

structure Frame (n t : ℕ) where
  x : Finset (Fin n)
  y : Finset (Fin n)
  z : Finset (Fin n)
  D : Finset (Fin n)
  S : Finset (Fin n)
  H : Finset (Fin n)
  K : Finset (Fin n)
  xc : x.card = t*t
  yc : y.card = t*t
  zc : z.card = t
  dc : D.card+10 = 3*t
  sc : S.card+4 = 2*t*t+3*t
  hc : H.card = t*t+t
  kc : K.card = t*t+t
  hf : (H \ D).card = t*t+5
  kf : (K \ D).card = t*t+5
  fresh : ((H ∪ K) \ D).card = 2*t*t+6
  zd : z ⊆ D
  ds : D ⊆ S
  hs : H ⊆ S
  ks : K ⊆ S
  xh : x ⊆ H
  yk : y ⊆ K
  xk : Disjoint x K
  yh : Disjoint y H
  xd : Disjoint x D
  yd : Disjoint y D
  zh : Disjoint z H
  zk : Disjoint z K
  th : Disjoint (H ∩ D) K

private lemma frameSplit (S : Finset (Fin n)) (k : ℕ) (hk : k ≤ S.card) :
    ∃ A B : Finset (Fin n), A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ A ∪ B = S ∧
      A.card = k ∧ B.card = S.card - k := by
  obtain ⟨A, ha, ca⟩ := Finset.exists_subset_card_eq hk
  refine ⟨A, S \ A, ha, Finset.sdiff_subset, Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset ha, ca, ?_⟩
  rw [Finset.card_sdiff_of_subset ha, ca]

private lemma frameLeft {A B C : Finset (Fin n)} (h : Disjoint A B) (ca : C ⊆ A) :
    Disjoint C B := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Finset.disjoint_left.mp h (ca hi) hj

private lemma frameFresh {A U D : Finset (Fin n)} (ad : Disjoint A D) (ud : U ⊆ D) :
    (A ∪ U) \ D = A := by
  ext i
  simp only [mem_sdiff, mem_union]
  exact ⟨fun h => h.1.elim id (fun hi => (h.2 (ud hi)).elim),
    fun hi => ⟨Or.inl hi, Finset.disjoint_left.mp ad hi⟩⟩

end EJRArms

open Finset EJRArms

set_option maxHeartbeats 1800000

theorem ejr_arms_frame {t : ℕ} (ht : 11≤t) : Nonempty (Frame (3*(t*t)) t) := by
  have bound : 2*(t*t)+3*t-4 ≤ (univ : Finset (Fin (3*(t*t)))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hh : 3*t ≤ t*t := Nat.mul_le_mul_right t (by omega)
    omega
  obtain ⟨S, _, cS⟩ := Finset.exists_subset_card_eq bound
  obtain ⟨D, F, ds, fs, df, _, cD, cF⟩ := frameSplit S (3*t-10) (by omega)
  obtain ⟨z, E, zd, ed, ze, _, cz, cE⟩ := frameSplit D t (by omega)
  obtain ⟨U, V, ue, ve, uv, _, cU, cV⟩ := frameSplit E (t-5) (by omega)
  obtain ⟨L, R, lf, rf, lr, cover, cL, cR⟩ := frameSplit F (t*t+5) (by omega)
  obtain ⟨B, C, bl, cl, bc, _, cB, cC⟩ := frameSplit L (t*t+1) (by omega)
  obtain ⟨x, xb, cx⟩ := Finset.exists_subset_card_eq (show t*t ≤ B.card by omega)
  obtain ⟨y, yr, cy⟩ := Finset.exists_subset_card_eq (show t*t ≤ R.card by omega)
  -- The two fresh parts L and W share the four voters of C.
  let W := R ∪ C
  have ud : U ⊆ D := ue.trans ed
  have vd : V ⊆ D := ve.trans ed
  have wf : W ⊆ F := union_subset rf (cl.trans lf)
  have xl : x ⊆ L := xb.trans bl
  have yw : y ⊆ W := yr.trans (subset_union_left : R ⊆ R ∪ C)
  have ld : Disjoint L D := frameLeft df.symm lf
  have wd : Disjoint W D := frameLeft df.symm wf
  have lu : Disjoint L U := (frameLeft ld.symm ud).symm
  have wv : Disjoint W V := (frameLeft wd.symm vd).symm
  have rc : Disjoint R C := (frameLeft lr cl).symm
  have cW : W.card = t*t+5 := by
    change (R ∪ C).card = _
    rw [card_union_of_disjoint rc]
    omega
  have lw : L ∪ W = F := by
    change L ∪ (R ∪ C) = _
    rw [← Finset.union_assoc, cover]
    exact Finset.union_eq_left.mpr (cl.trans lf)
  have xw : Disjoint x W :=
    Finset.disjoint_union_right.mpr ⟨frameLeft lr xl, frameLeft bc xb⟩
  have xd : Disjoint x D := frameLeft ld xl
  have yd : Disjoint y D := frameLeft wd yw
  have hsub : (L ∪ U) ∩ D ⊆ U := by
    intro i hi
    obtain ⟨hu, hd⟩ := mem_inter.mp hi
    exact (mem_union.mp hu).elim (fun il => (disjoint_left.mp ld il hd).elim) id
  refine ⟨{
    x := x
    y := y
    z := z
    D := D
    S := S
    H := L ∪ U
    K := W ∪ V
    xc := cx
    yc := cy
    zc := cz
    dc := by omega
    sc := by rw [Nat.mul_assoc 2 t t]; omega
    hc := by rw [card_union_of_disjoint lu]; omega
    kc := by rw [card_union_of_disjoint wv]; omega
    hf := by rw [frameFresh ld ud, cL]
    kf := by rw [frameFresh wd vd, cW]
    fresh := by
      rw [Finset.union_sdiff_distrib, frameFresh ld ud, frameFresh wd vd, lw,
        Nat.mul_assoc 2 t t]
      omega
    zd := zd
    ds := ds
    hs := union_subset (lf.trans fs) (ud.trans ds)
    ks := union_subset (wf.trans fs) (vd.trans ds)
    xh := xl.trans subset_union_left
    yk := yw.trans subset_union_left
    xk := disjoint_union_right.mpr ⟨xw, (frameLeft xd.symm vd).symm⟩
    yh := disjoint_union_right.mpr ⟨frameLeft lr.symm yr, (frameLeft yd.symm ud).symm⟩
    xd := xd
    yd := yd
    zh := disjoint_union_right.mpr ⟨frameLeft ld.symm zd, (frameLeft ze.symm ue).symm⟩
    zk := disjoint_union_right.mpr ⟨frameLeft wd.symm zd, (frameLeft ze.symm ve).symm⟩
    th := frameLeft (disjoint_union_right.mpr ⟨frameLeft wd.symm ud, uv⟩) hsub
  }⟩
