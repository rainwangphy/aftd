import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchCutArea
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ordinal_ef1_batch_bin_bound

Topic: fair_division   Node: 8ad714156c76

Provenance: helper lemma. OP-4259, IN-2621. Auxiliary finite inequalities for the cut model in experiments 75010 and 75256, motivated by the owner-change metric of arXiv:2612.18859. The hypotheses on the charges are conditional.

For h=g+1, assume the local even-length tests in bins of width W and budget R for all 2h-endpoint cuts. Let U be a nonempty family of windows each containing at least 2h bins and of mass at most ε after adding one per bin. If V is their union and N the number of all bins, then (2h−1)W(|V|−(2h−1)|U|) ≤ (R+N+4h+3ε)².
-/

open Finset
set_option maxHeartbeats 2000000

namespace BatchWindow

-- Use an even test length just below W/(2(a+1)).
private lemma product {W a b : ℝ} (hw : 2 ≤ W) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (localTest : ∀ k : ℕ, 2*(k:ℝ)+1 < W →
        2*(k:ℝ)*(1-((2*(k:ℝ)+1)*a)/(W-(2*(k:ℝ)+1))) ≤ b) :
    W/4 ≤ (a+1)*(b+2) := by
  let n := ⌊W/(4*(a+1))⌋₊
  have p : 0 < 4*(a+1) := by linarith
  have hi : W < ((n:ℝ)+1)*(4*(a+1)) := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one _)
  have lo : (n:ℝ)*(4*(a+1)) ≤ W :=
    (le_div_iff₀ p).mp (Nat.floor_le (div_nonneg (by linarith) p.le))
  suffices bound : (n:ℝ) ≤ b+1 by
    linarith only [hi,mul_le_mul_of_nonneg_left bound p.le]
  by_cases h : n=0
  · rw [h,Nat.cast_zero]
    linarith
  let k := n-1
  have eq : (n:ℝ)=(k:ℝ)+1 := by exact_mod_cast (show n=k+1 by dsimp [k];omega)
  rw [eq] at lo
  have t : 2*(k:ℝ)+1 < W := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have e : ((2*(k:ℝ)+1)*a)/(W-(2*(k:ℝ)+1)) ≤ 1/2 :=
    (div_le_iff₀ (by linarith : 0 < W-(2*(k:ℝ)+1))).mpr
      (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  linarith only [eq,localTest k t,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) k)]

variable {ι : Type} [LinearOrder ι] [LocallyFiniteOrder ι]

private lemma high_window (U : Finset (ι × ι)) (B : ι → ℝ) (pos : ∀ i, 0 ≤ B i)
    (g : ℕ) (ne : U.Nonempty) (sz : ∀ w ∈ U, 2*g+2 ≤ (Icc w.1 w.2).card) :
    ∃ w ∈ U, ∃ K ⊆ Icc w.1 w.2, ∃ P : ℝ, 0 ≤ P ∧ K.card = 2*g+2 ∧
      (∀ i ∈ K, P ≤ B i) ∧ ∀ v ∈ U, ((Icc v.1 v.2).filter (fun i => P < B i)).card ≤ 2*g+1 := by
  classical
  let bins := U.biUnion (fun v => Icc v.1 v.2)
  let ok := fun p : ℝ => ∃ w ∈ U, ∃ K ⊆ Icc w.1 w.2,
    K.card=2*g+2 ∧ ∀ i ∈ K, p ≤ B i
  let possible := (bins.image B).filter ok
  have candidate (v : ι × ι) (hv : v ∈ U) (H : Finset ι)
      (hs : H ⊆ Icc v.1 v.2) (c : H.card=2*g+2) :
      ∃ i ∈ H, B i ∈ possible := by
    obtain ⟨i,hi,least⟩ := exists_min_image H B (card_pos.mp (by omega))
    exact ⟨i,hi,mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_biUnion.mpr ⟨v,hv,hs hi⟩,rfl⟩,
        v,hv,H,hs,c,least⟩⟩
  have live : possible.Nonempty := by
    obtain ⟨v,hv⟩ := ne
    obtain ⟨H,hs,c⟩ := exists_subset_card_eq (sz v hv)
    obtain ⟨i,_,hi⟩ := candidate v hv H hs c
    exact ⟨_,hi⟩
  obtain ⟨P,pm,peak⟩ := exists_max_image possible id live
  obtain ⟨mem,w,uw,K,sub,szK,hi⟩ := mem_filter.mp pm
  have nn : 0 ≤ P := by
    obtain ⟨i,_,e⟩ := mem_image.mp mem
    exact (pos i).trans_eq e
  refine ⟨w,uw,K,sub,P,nn,szK,hi,?_⟩
  intro v hv
  by_contra fail
  obtain ⟨H,hs,c⟩ := exists_subset_card_eq (lt_of_not_ge fail)
  obtain ⟨i,hi,hp⟩ := candidate v hv H (hs.trans (filter_subset _ _)) c
  exact (not_le.mpr (mem_filter.mp (hs hi)).2) (peak _ hp)

end BatchWindow
open BatchWindow

theorem ordinal_ef1_batch_bin_bound {ι : Type} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrder ι]
    (g : ℕ) (a b : ι → ℝ) (R W ε : ℝ) (U : Finset (ι × ι))
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hw : 2 ≤ W) (he : 0 ≤ ε)
    (nu : U.Nonempty) (sz : ∀ w ∈ U, 2*g+2 ≤ (Finset.Icc w.1 w.2).card)
    (small : ∀ w ∈ U, (∑ i ∈ Finset.Icc w.1 w.2, (a i+1)) ≤ ε)
    (localTest : ∀ i, ∀ k : ℕ, 2*(k:ℝ)+1 < W →
        2*(k:ℝ)*(1-((2*(k:ℝ)+1)*a i)/(W-(2*(k:ℝ)+1))) ≤ b i)
    (batch : ∀ E : Finset ι, E.card = 2*g+2 →
      (∑ i ∈ E, b i) + (∑ i ∈ Finset.univ.filter
        (fun i => i ∉ E ∧ (E.filter (fun j => j < i)).card % 2 = 1), a i) ≤ R) :
    let V := U.biUnion (fun w => Finset.Icc w.1 w.2)
    (2*(g:ℝ)+1)*W*((V.card:ℝ)-(2*g+1)*U.card) ≤
      (R+Fintype.card ι+4*(g+1:ℝ)+3*ε)^2 := by
  classical
  intro V
  let A := fun i => a i+1
  let B := fun i => b i+2
  have an (i) : 0 ≤ A i := by unfold A; linarith [ha i]
  have bn (i) : 0 ≤ B i := by unfold B; linarith [hb i]
  obtain ⟨w,uw,K,sub,P,np,ck,high,cap⟩ := high_window U B bn g nu sz
  let S := V.filter (fun i => B i ≤ P)
  let bad := fun v : ι × ι => (Icc v.1 v.2).filter (fun i => P < B i)
  have count : V.card ≤ S.card+U.card*(2*g+1) := by
    have cover : V ⊆ S ∪ U.biUnion bad := by
      intro i hi
      rcases le_or_gt (B i) P with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
      obtain ⟨v,hv,iv⟩ := mem_biUnion.mp hi
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨iv,h⟩⟩)
    have s : (∑ v ∈ U, (bad v).card) ≤ ∑ _v ∈ U, (2*g+1) := sum_le_sum cap
    rw [sum_const,smul_eq_mul] at s
    exact (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le.trans s) _))
  have keep (i) (hi : i ∈ S) : A i ≤ ε ∧ 0 ≤ B i ∧ B i ≤ P := by
    obtain ⟨iv,bi⟩ := mem_filter.mp hi
    obtain ⟨v,hv,h⟩ := mem_biUnion.mp iv
    exact ⟨(single_le_sum (f:=A) (fun j _ => an j) h).trans (small v hv),bn i,bi⟩
  let mid := fun E : Finset ι =>
    univ.filter (fun i => i ∉ E ∧ (E.filter (fun j => j < i)).card % 2 = 1)
  have budget (E : Finset ι) (ec : E.card=2*g+2) :
      (∑ i ∈ E, B i) + (∑ i ∈ mid E, A i) ≤ R+Fintype.card ι+4*(g+1:ℝ) := by
    have c : ((mid E).card:ℝ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ (mid E)
    have h : (∑ i ∈ E, b i) + (∑ i ∈ mid E, a i) ≤ R := batch E ec
    simp only [A,B,sum_add_distrib,sum_const,nsmul_eq_mul,ec,mul_one]
    push_cast
    linarith only [c,h]
  have area := ordinal_ef1_batch_cut_area g A B _ P ε w.1 w.2 K S an np he sub
    (small w uw) ck high keep budget
  have cc : (V.card:ℝ) ≤ (S.card:ℝ)+(U.card:ℝ)*(2*g+1) := by exact_mod_cast count
  have mass : (S.card:ℝ)*(W/4) ≤ ∑ i ∈ S, A i*B i := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun i _ => BatchWindow.product hw (ha i) (hb i) (localTest i)
  have q : 0 ≤ 2*(g:ℝ)+1 := by positivity
  have W0 : 0 ≤ W := by linarith
  linarith only [area,mul_le_mul_of_nonneg_left mass q,
    mul_le_mul_of_nonneg_left cc (mul_nonneg q W0)]
