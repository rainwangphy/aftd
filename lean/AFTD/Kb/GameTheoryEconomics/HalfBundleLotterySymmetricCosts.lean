import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceVariableCost
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# half_bundle_lottery_symmetric_costs

Topic: fair_division   Node: 908317e40d23

Provenance: original. Related work: OP-4146. The deletion criterion in half_bundle_lottery_deletion_weights uses common bounds on costs paid across agents. The motivating arXiv:2612.31277 gives an unconditional share guarantee in Lemma 3.1. Experiments 83116 and 83154.

Let there be n agents and m goods, with positive real entitlements b summing to at most one, positive agent thresholds k and nonnegative costs w on goods. Each agent i has a nonnegative monotone real valuation v(i) and a prescribed probability distribution p(i) on bundles, with each good requested with probability at most b(i). Let q be a probability distribution on r indices and σ(j) a permutation of goods at each index, with v(i,σ(j)S) = v(i,S) for every i,j and every bundle S. For each i, each nonempty S of positive p(i) mass and each nonempty T, assume p(i,T) equals (1−p(i,∅)) times the sum of q(j) over indices sending S to T. For every such i,S and every subset U of S of total cost strictly below k(i), there is a subset A of S disjoint from U, costing at most k(i) and satisfying v(i,S) ≤ 2v(i,A). Then half_bundle_lottery v p (6/7) holds. A finite joint lottery realizes exactly the prescribed request distributions, awarding pairwise disjoint subsets of the corresponding requests in every outcome, with probability of requesting S and receiving at least half its value at least 6/7 times p(i,S) for each i,S.
-/

noncomputable section
namespace HalfOrbit
open Finset HalfMenus
variable {n m r : ℕ}
set_option maxHeartbeats 1500000

lemma active_mass {p : Price m} (hp : p ∈ Lottery ℝ (Bundle m)) :
    (∑ S, if S = ∅ then 0 else p S) = 1 - p ∅ := by
  have hh : (∑ S, if S = ∅ then p S else 0) = p ∅ := by simp
  apply eq_sub_of_add_eq
  rw [← hh,← sum_add_distrib]
  refine Eq.trans (sum_congr rfl (g:=p) ?_) hp.2
  intro S _
  split <;> simp

lemma average (u : Price m) (hu : u ∅ = 0) (p : Price m)
    (q : Fin r → ℝ) (σ : Fin r → Equiv.Perm (Fin m)) (S : Bundle m)
    (hs : ∀ T, T ≠ ∅ → p T = (1-p ∅) *
      (∑ j, if S.map (σ j).toEmbedding = T then q j else 0)) :
    (∑ T, u T*p T) = (1-p ∅)*(∑ j, u (S.map (σ j).toEmbedding)*q j) := by
  have pair (T : Bundle m) : u T * p T =
      (1-p ∅)*(∑ j, if S.map (σ j).toEmbedding = T then u T*q j else 0) := by
    by_cases he : T = ∅
    · simp [he,hu]
    rw [hs T he, mul_left_comm, mul_sum]
    simp only [mul_ite,mul_zero]
  simp_rw [pair]
  rw [← mul_sum,sum_comm]
  simp

lemma realize (v p : Fin n → Price m) (w : Fin n → Bundle m → Bool → ℝ)
    (σ : Fin r → Equiv.Perm (Fin m)) (q : Fin r → ℝ)
    (hq : q ∈ Lottery ℝ (Fin r)) (X : Fin n → Bundle m)
    (hd : ∀ i j, i ≠ j → Disjoint (X i) (X j)) :
    ∃ Y : Fin n → Bundle m, (∀ i j, i ≠ j → Disjoint (Y i) (Y j)) ∧
      (∑ i, ∑ j, gain (v i) (w i) ((X i).map (σ j).toEmbedding) * q j) ≤
        ∑ i, gain (v i) (w i) (Y i) := by
  have hn : (univ : Finset (Fin r)).Nonempty := by
    by_contra he
    have h := hq.2
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at h
    norm_num at h
  let a (j : Fin r) := ∑ i, gain (v i) (w i) ((X i).map (σ j).toEmbedding)
  obtain ⟨j,_,hj⟩ := exists_max_image univ a hn
  refine ⟨fun i => (X i).map (σ j).toEmbedding, fun i l hil =>
    (disjoint_map _).mpr (hd i l hil),?_⟩
  rw [sum_comm]
  calc
    _ = ∑ k, a k * q k := by simp only [a,sum_mul]
    _ ≤ ∑ k, a j * q k := sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hj k hk) (hq.1 k)
    _ = a j := by rw [← mul_sum,hq.2,mul_one]
end HalfOrbit
end

open Finset HalfMenus
set_option maxHeartbeats 2200000

theorem half_bundle_lottery_symmetric_costs
    {n m r : ℕ} (b k : Fin n → ℝ) (w : Fin m → ℝ)
    (v p : Fin n → Finset (Fin m) → ℝ) (σ : Fin r → Equiv.Perm (Fin m)) (q : Fin r → ℝ)
    (hb : ∀ i, 0 < b i) (hs : (∑ i, b i) ≤ 1) (hk : ∀ i, 0 < k i) (hw : ∀ e, 0 ≤ w e)
    (hv : ∀ i, is_monotone_valuation (v i))
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hl : ∀ i e, (∑ S, if e ∈ S then p i S else 0) ≤ b i)
    (hq : q ∈ Lottery ℝ (Fin r))
    (hsym : ∀ i S, S ≠ ∅ → 0 < p i S → ∀ T, T ≠ ∅ →
      p i T = (1 - p i ∅) * (∑ j, if S.map (σ j).toEmbedding = T then q j else 0))
    (hval : ∀ i j S, v i (S.map (σ j).toEmbedding) = v i S)
    (hwin : ∀ i S T, S ≠ ∅ → 0 < p i S → T ⊆ S → (∑ e ∈ T, w e) < k i →
      ∃ A, A ⊆ S ∧ Disjoint A T ∧ (∑ e ∈ A, w e) ≤ k i ∧ v i S ≤ 2 * v i A) :
    half_bundle_lottery v p (6/7) := by
  classical
  refine HalfMenus.access v p hv hp _ (by norm_num) (by norm_num) ?_
  intro d
  let u i := uplift (v i) (p i) (d i)
  let x i := 1 - p i ∅
  let valr i := ∑ S, u i S * p i S
  let z i := valr i / x i
  let R := univ.filter (fun i => 0 < x i)
  let a (i : Fin n) (S : Bundle m) := if S = ∅ then (-1:ℝ) else z i
  let f (i : Fin n) (A : Bundle m) := ∑ j, gain (v i) (d i) (A.map (σ j).toEmbedding)*q j
  have hxp (i) (hi : i ∈ R) : 0 < x i := (mem_filter.mp hi).2
  have hu (i) (S) : 0 ≤ u i S := by
    unfold u uplift
    split
    · exact le_max_right _ _
    exact le_rfl
  have hz (i) (hi : i ∈ R) : 0 ≤ z i := div_nonneg
    (sum_nonneg fun S _ => mul_nonneg (hu i S) ((hp i).1 _)) (hxp i hi).le
  have qual (i) (hi : i ∈ R) (S) : z i ≤ a i S ↔ S ≠ ∅ := by
    unfold a
    split
    · rename_i he
      simp [he,show ¬ z i ≤ -1 by linarith [hz i hi]]
    · rename_i he
      simp [he]
  have tail (i) (hi : i ∈ R) :
      (∑ S, if z i ≤ a i S then p i S else 0) = x i := by
    simp_rw [qual i hi,ne_eq,ite_not]
    exact HalfOrbit.active_mass (hp i)
  have hf (i A) : 0 ≤ f i A := sum_nonneg fun j _ =>
    mul_nonneg (gain_nn (hv i) _ _) (hq.1 j)
  have ok (i) (hi : i ∈ R) (S T) (hS : 0 < p i S) (h : z i ≤ a i S)
      (hT : T ⊆ S) (ht : (∑ e ∈ T, w e) < k i) :
      ∃ A, A ⊆ S ∧ Disjoint A T ∧ (∑ e ∈ A, w e) ≤ k i ∧ z i ≤ f i A := by
    have he := (qual i hi S).mp h
    obtain ⟨A,hA,hD,hk',hv'⟩ := hwin i S T he hS hT ht
    refine ⟨A,hA,hD,hk',?_⟩
    apply (div_le_iff₀ (hxp i hi)).mpr
    have hprice : valr i = x i * (∑ j, u i (S.map (σ j).toEmbedding)*q j) :=
      HalfOrbit.average (u i) (uplift_zero (hv i) _ _) (p i) q σ S (hsym i S he hS)
    rw [hprice,mul_comm (f i A)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right ?_ (hq.1 j)) (hxp i hi).le
    have ha : A.map (σ j).toEmbedding ⊆ S.map (σ j).toEmbedding := map_subset_map.mpr hA
    have hl' := paid (v i) (d i) (A.map (σ j).toEmbedding) (S.map (σ j).toEmbedding)
      (by rw [inter_eq_right.mpr ha,hval,hval]; exact hv')
    unfold u uplift
    split
    · exact max_le (sub_le_sub hl' le_rfl) (gain_nn (hv i) _ _)
    exact gain_nn (hv i) _ _
  obtain ⟨X,hD,hX⟩ := half_bundle_price_variable_cost R b k z w p f a hw
    (fun i _ => hk i) hz (fun i _ => hb i)
    ((sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun i _ _ => (hb i).le)).trans hs)
    (fun i _ => hp i) (fun i _ => hl i) (fun i hi => (tail i hi).symm ▸ hxp i hi)
    (fun i _ => hf i) ok
  obtain ⟨Y,hY,hY'⟩ := HalfOrbit.realize v p d σ q hq X hD
  refine ⟨Y,hY,le_trans ?_ hY'⟩
  have eq : (∑ i, valr i) =
      ∑ i ∈ R, z i * (∑ S, if z i ≤ a i S then p i S else 0) := by
    rw [← sum_subset (subset_univ R) (f:=valr) (by
      intro i _ hi
      have hn : ¬0 < x i := fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩)
      refine sum_eq_zero fun S _ => ?_
      by_cases he : S = ∅
      · simp [he,u,uplift_zero (hv i)]
      have hle : p i S ≤ x i := by
        rw [show x i = _ from (HalfOrbit.active_mass (hp i)).symm]
        have h := single_le_sum (f:=fun A => if A = ∅ then 0 else p i A)
          (fun A _ => by split; exact le_rfl; exact (hp i).1 A) (mem_univ S)
        simpa [he] using h
      rw [show p i S = 0 by linarith [(hp i).1 S],mul_zero])]
    refine sum_congr rfl fun i hi => ?_
    rw [tail i hi]
    exact (div_mul_cancel₀ _ (hxp i hi).ne').symm
  change 6/7 * (∑ i, valr i) ≤ ∑ i, f i (X i)
  rw [eq]
  exact hX.trans (sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun i _ _ => hf i _))
