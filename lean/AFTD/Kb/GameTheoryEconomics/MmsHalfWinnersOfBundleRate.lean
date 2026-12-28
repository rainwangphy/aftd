import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UniversalHalfBundleRate
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery

/-!
# mms_half_winners_of_bundle_rate

Topic: fair_division   Node: 0021fc93be35

Provenance: helper lemma. OP-4106, IN-3127. Application of the universal rate formulation of OP-4146 to the first allocation of mms_two_fold_of_seven_ninths. Compare arXiv:2612.31277, Lemma 3.1.

For any c between zero and one with universal conditional half-bundle rate c, any n positive and m natural and any n normalized monotone subadditive real valuations on m goods, some allocation gives at least c times n agents at least half of their n-way maximin share.
-/

set_option maxHeartbeats 1500000
open Finset

theorem mms_half_winners_of_bundle_rate (c : ℝ) (_hc : 0 ≤ c) (hc' : c ≤ 1)
    (h : universal_half_bundle_rate c) (n m : ℕ) (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ σ : Fin m → Fin n, c*n ≤ ((Finset.univ.filter fun i =>
      (1/2:ℝ) * maximin_share (v i) n ≤ v i (bundle_of σ i)).card : ℝ) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hi (i : Fin n) : ∃ P : Fin m → Fin n,
      ∀ j, maximin_share (v i) n ≤ v i (bundle_of P j) := by
    obtain ⟨P,hP⟩ := exists_eq_ciSup_of_finite
      (f := fun Q : Fin m → Fin n => ⨅ j, v i (bundle_of Q j))
    refine ⟨P, fun j => ?_⟩
    unfold maximin_share
    rw [← hP]
    exact ciInf_le (Finite.bddBelow_range _) j
  choose P hp using hi
  by_cases h2 : 2 ≤ n
  swap
  · have he : n = 1 := by omega
    subst n
    refine ⟨P 0, ?_⟩
    have h0 : 0 ≤ v 0 (bundle_of (P 0) 0) :=
      (hv 0).2.1.1.trans ((hv 0).2.1.2 _ _ (empty_subset _))
    have hw (i : Fin 1) : (1/2:ℝ) * maximin_share (v i) 1 ≤ v i (bundle_of (P 0) i) := by
      rw [Subsingleton.elim i 0]
      linarith [hp 0 0]
    rw [filter_true_of_mem (fun i _ => hw i)]
    simpa using hc'
  let b := (n : ℝ)⁻¹
  have bp : 0 < b := by unfold b; positivity
  have b1 : (∑ _ : Fin n, b) = 1 := by
    simp [b, mul_inv_cancel₀ (show (n:ℝ) ≠ 0 by positivity)]
  let p (i : Fin n) (S : Finset (Fin m)) :=
    ∑ j : Fin n, if bundle_of (P i) j = S then b else 0
  have dist (i) : p i ∈ Lottery ℝ (Finset (Fin m)) := by
    constructor
    · intro S
      exact sum_nonneg fun j _ => by split; exact bp.le; exact le_rfl
    · change (∑ S, p i S) = 1
      unfold p
      rw [sum_comm]
      simpa using b1
  have load (i) (e : Fin m) : (∑ S : Finset (Fin m), if e ∈ S then p i S else 0) ≤ b := by
    simp only [p, ite_sum_zero]
    rw [sum_comm]
    have single (j : Fin n) :
        (∑ S : Finset (Fin m), if e ∈ S then (if bundle_of (P i) j = S then b else 0)
          else 0) = if P i e = j then b else 0 := by
      rw [sum_eq_single_of_mem (bundle_of (P i) j) (mem_univ _)]
      · simp [bundle_of]
      · intro T _ ht
        simp [Ne.symm ht]
    simp [single]
  obtain ⟨Ω,inst,q,B,A,hq,_,hd,hprob⟩ :=
    h n m h2 (fun _ => b) v p (fun _ => bp) b1 hv dist load
  let τ (ω : Ω) (e : Fin m) :=
    if ha : ∃ i, e ∈ A ω i then ha.choose else (⟨0,hn⟩ : Fin n)
  have sub (ω : Ω) (i : Fin n) : A ω i ⊆ bundle_of (τ ω) i := by
    intro e he
    have ex : ∃ j, e ∈ A ω j := ⟨i,he⟩
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [τ, dif_pos ex]
    by_contra ne
    exact disjoint_left.mp (hd ω _ _ ne) ex.choose_spec he
  let W (σ : Fin m → Fin n) (i : Fin n) :=
    (1/2:ℝ) * maximin_share (v i) n ≤ v i (bundle_of σ i)
  have one (i : Fin n) : c ≤ ∑ ω, if W (τ ω) i then q ω else 0 := by
    have term (S : Finset (Fin m)) :
        c * p i S ≤ ∑ ω, if B ω i = S then (if W (τ ω) i then q ω else 0) else 0 := by
      by_cases good : maximin_share (v i) n ≤ v i S
      · refine (hprob i S).2.trans (sum_le_sum fun ω _ => ?_)
        by_cases hs : B ω i = S
        · by_cases hy : v i S ≤ 2 * v i (A ω i)
          · have hw : W (τ ω) i := by
              unfold W
              linarith only [good,hy,(hv i).2.1.2 _ _ (sub ω i)]
            simp [hs,hy,hw]
          · simp only [hs,hy,and_false,if_false,if_true]
            split
            · exact hq.1 _
            exact le_rfl
        · simp [hs]
      · have hz : p i S = 0 := by
          apply sum_eq_zero
          intro j _
          have hj : bundle_of (P i) j ≠ S := fun hj => good (hj ▸ hp i j)
          exact if_neg hj
        rw [hz,mul_zero]
        apply sum_nonneg
        intro ω _
        split_ifs <;> first | exact hq.1 _ | exact le_rfl
    calc
      c = ∑ S, c * p i S := by rw [← mul_sum, (dist i).2, mul_one]
      _ ≤ ∑ S, ∑ ω, if B ω i = S then (if W (τ ω) i then q ω else 0) else 0 :=
        sum_le_sum fun S _ => term S
      _ = _ := by rw [sum_comm]; simp
  let count (σ : Fin m → Fin n) := (univ.filter (W σ)).card
  obtain ⟨σ,_,opt⟩ := exists_max_image univ count univ_nonempty
  refine ⟨σ, ?_⟩
  change c * n ≤ (count σ : ℝ)
  calc
    c * n = ∑ _ : Fin n, c := by simp [mul_comm]
    _ ≤ ∑ i, ∑ ω, if W (τ ω) i then q ω else 0 := sum_le_sum fun i _ => one i
    _ = ∑ ω, (count (τ ω) : ℝ) * q ω := by
      rw [sum_comm]
      refine sum_congr rfl fun ω _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω, (count σ : ℝ) * q ω :=
      sum_le_sum fun ω _ => mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (opt (τ ω) (mem_univ _))) (hq.1 _)
    _ = _ := by rw [← mul_sum, hq.2, mul_one]
