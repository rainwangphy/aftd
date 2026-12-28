import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainClipFamily

/-!
# balanced_chain_perturb

Topic: combinatorics   Node: cd187c1104e6

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the gap in size in §7 of arXiv:2612.39219. The probability law uses centered coefficients on a net of states at each scale.

On n positive sites let a finite collection of subsets have positive integer scales, at most C s^16 subsets counted with multiplicity at each s. Give each subset an independent finite grid of centered real coefficients bounded by δ/(10^7 (C+1) s^11). One can retain at least half the product grid and assign perturbations b of magnitude at most δ. For any two retained grid points differing only at scale s, the change in b is bounded in magnitude at every site by the change in the sum of coefficients of subsets containing it, and equals that change except on at most 2n/(10^9 s) sites.
-/

open Finset in
set_option maxHeartbeats 800000 in
theorem balanced_chain_grid_variance {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : ι → ℕ) (v : (i : ι) → Fin (u i + 1) → ℝ) (mean : ∀ i, ∑ j, v i j = 0)
    (T : Finset ι) (B : ℝ) (small : ∀ i ∈ T, ∀ j, |v i j| ≤ B) :
    (∑ x : (i : ι) → Fin (u i + 1), (∑ i ∈ T, v i (x i))^2) ≤
      (Fintype.card ((i : ι) → Fin (u i + 1)) : ℝ) * T.card * B^2 := by
  let Ω := (i : ι) → Fin (u i + 1)
  have cross (i j : ι) (hne : j ≠ i) : (∑ x : Ω, v i (x i) * v j (x j)) = 0 := by
    rw [← (Equiv.piSplitAt i (fun l => Fin (u l + 1))).symm.sum_comp
      (fun x => v i (x i) * v j (x j)), Fintype.sum_prod_type_right]
    apply sum_eq_zero
    intro z _
    change (∑ a, v i ((Equiv.piSplitAt i (fun l => Fin (u l + 1))).symm (a,z) i) *
        v j ((Equiv.piSplitAt i (fun l => Fin (u l + 1))).symm (a,z) j)) = 0
    simp [Equiv.piSplitAt, hne, ← sum_mul, mean]
  have diag (x : Ω) : (∑ i ∈ T, v i (x i) * v i (x i)) ≤ (T.card : ℝ) * B^2 := by
    calc
      _ ≤ ∑ _i ∈ T, B^2 := by
        refine sum_le_sum fun i hi => ?_
        simpa only [sq_abs, ← pow_two] using
          pow_le_pow_left₀ (abs_nonneg (v i (x i))) (small i hi (x i)) 2
      _ = _ := by simp
  calc
    _ = ∑ x : Ω, ∑ i ∈ T, v i (x i) * v i (x i) := by
      simp_rw [pow_two, sum_mul_sum]
      conv_lhs => rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm, sum_eq_single_of_mem i hi]
      exact fun j _ hne => cross i j hne
    _ ≤ ∑ _x : Ω, (T.card : ℝ) * B^2 := sum_le_sum fun x _ => diag x
    _ = _ := by simp [Ω, mul_assoc]

open Finset in
set_option maxHeartbeats 2200000 in
theorem balanced_chain_perturb {n C : ℕ} (np : 0<n) {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ι → ℕ) (hr : ∀ i, 0 < r i)
    (hc : ∀ s : ℕ, (univ.filter (fun i => r i = s)).card ≤ C*s^16)
    (W : ι → Finset (Fin n)) (δ : ℝ) (dp : 0<δ)
    (u : ι → ℕ) (v : (i : ι) → Fin (u i + 1) → ℝ)
    (mean : ∀ i, ∑ j, v i j = 0)
    (bound : ∀ i j, |v i j| * (r i : ℝ)^11 * (10000000*((C:ℝ)+1)) ≤ δ) :
    ∃ (E : Finset ((i : ι) → Fin (u i+1))) (b : ((i : ι) → Fin (u i+1)) → Fin n → ℝ),
      Fintype.card ((i : ι) → Fin (u i+1)) ≤ 2*E.card ∧ (∀ x i, |b x i| ≤ δ) ∧
      ∀ s : ℕ, 0<s → ∀ x ∈ E, ∀ y ∈ E, (∀ j, r j ≠ s → x j = y j) →
        (∀ i, |b x i - b y i| ≤ |∑ j : ι, if i ∈ W j then v j (x j) - v j (y j) else 0|) ∧
        1000000000*s*(univ.filter (fun i =>
          b x i - b y i ≠ ∑ j : ι, if i ∈ W j then v j (x j) - v j (y j) else 0)).card ≤ 2*n := by
  let Ω := (i : ι) → Fin (u i + 1)
  let T (s : ℕ) := univ.filter (fun j => r j = s)
  let N := univ.sup r
  let w (i : Fin n) (j : ι) (a : Fin (u j+1)) := if i ∈ W j then v j a else 0
  let g (s : ℕ) (x : Ω) (i : Fin n) := ∑ j ∈ T s, w i j (x j)
  have variance : ∀ s ∈ Ico 1 (N+1), ∀ i : Fin n,
      (∑ x, (g s x i)^2) ≤ (Fintype.card Ω : ℝ) * (C * (s : ℝ)^16) *
        (δ / ((s : ℝ)^11 * (10000000 * ((C : ℝ)+1))))^2 := by
    intro s hs i
    have sp : 0 < (s : ℝ) := by
      have hp : 0 < s := (mem_Ico.mp hs).1
      exact_mod_cast hp
    have small : ∀ j ∈ T s, ∀ k, |w i j k| ≤ δ / ((s : ℝ)^11 * (10000000 * ((C : ℝ)+1))) := by
      intro j hj k
      unfold w
      split
      · rw [le_div_iff₀ (by positivity), ← mul_assoc, ← (mem_filter.mp hj).2]
        exact bound j k
      · rw [abs_zero]; positivity
    have centered : ∀ j, ∑ k, w i j k = 0 := by
      intro j
      by_cases h : i ∈ W j <;> simp [w, h, mean]
    refine (balanced_chain_grid_variance u (w i) centered (T s) _ small).trans ?_
    have hs' : ((T s).card : ℝ) ≤ C * (s : ℝ)^16 := by exact_mod_cast hc s
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' (by positivity)) (by positivity)
  obtain ⟨E,b,size,small,step⟩ := balanced_chain_clip_family (C := C) (N := N) np dp g variance
  refine ⟨E,b,size,small,?_⟩
  intro s sp x hx y hy fixed
  by_cases hs : s ∈ Ico 1 (N+1)
  · have same : ∀ t ∈ Ico 1 (N+1), t ≠ s → ∀ i, g t x i = g t y i := by
      intro t _ hne i
      refine sum_congr rfl fun j hj => ?_
      rw [fixed j (by rw [(mem_filter.mp hj).2]; exact hne)]
    have sub (i : Fin n) : g s x i - g s y i =
        ∑ j : ι, if i ∈ W j then v j (x j) - v j (y j) else 0 := by
      unfold g T
      rw [← sum_sub_distrib, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases hrj : r j = s
      · by_cases hw : i ∈ W j <;> simp [w, hw, hrj]
      · simp [hrj, fixed j hrj]
    simp_rw [← sub]
    exact step s hs x hx y hy same
  · have heq : x = y := by
      funext j
      apply fixed
      intro e
      apply hs
      rw [← e]
      exact mem_Ico.mpr ⟨hr j, Nat.lt_succ_of_le (le_sup (mem_univ _))⟩
    subst y
    simp
