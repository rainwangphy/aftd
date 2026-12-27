import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousCdfTransport
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousHiddenCut

/-!
# condorcet_oblivious_hidden_transfer

Topic: social_choice   Node: 800ebfba0615

Provenance: original. Related work: OP-4157, IN-2930. Rank relaxation of the four-seat sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling/hidden.md. Independent sampling motivation in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666. For one-dimensional order couplings see https://arxiv.org/pdf/1602.05807#page=5. These statements concern rank distributions, without a claim of a common deterministic outsider.

Take a finite type I with probability weights p, t>0 with 4t³=1, a natural n and r in {1,2,3,4}. Let u and F_x for x in I be nondecreasing real sequences on the naturals, zero at index zero and one at n. Assume the p-average of the F_x is u at every index. Put d=(4−r)t/4, G_x(i)=F_x(i)^r u(i)^(4−r), and H_x(i)=min(u(i),d)+w(i) F_x(i) with w(i)=0 if u(i)≤d and 1−d/u(i) otherwise. Each H_x is nondecreasing, zero at zero and one at n, and their p-average equals u at every index. There exist nonnegative arrays J_x on pairs of naturals with row i sum over j<n equal to G_x(i+1)−G_x(i) for all i and column j sum over i<n equal to H_x(j+1)−H_x(j) for all j. In the n by n square the mass with i≤j is at least 1−3t/4 for every x and on p-average.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_hidden_transfer
    {I : Type} [Fintype I] (t : ℝ) (ht : 0 < t) (hc : 4*t^3 = 1)
    (r n : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 4)
    (p : I → ℝ) (hp : ∀ x, 0 ≤ p x) (ps : ∑ x, p x = 1)
    (u : ℕ → ℝ) (mu : Monotone u) (u₀ : u 0 = 0) (un : u n = 1)
    (F : I → ℕ → ℝ) (mf : ∀ x, Monotone (F x))
    (f₀ : ∀ x, F x 0 = 0) (fn : ∀ x, F x n = 1)
    (cal : ∀ i, ∑ x, p x * F x i = u i) :
    let d := (4-(r:ℝ))*t/4
    let H := fun x i => min (u i) d + (if u i ≤ d then 0 else 1-d/u i)*F x i
    let G := fun x i => F x i ^ r * u i ^ (4-r)
    (∀ x, Monotone (H x) ∧ H x 0 = 0 ∧ H x n = 1) ∧
    (∀ i, ∑ x, p x * H x i = u i) ∧
    ∃ J : I → ℕ → ℕ → ℝ,
      (∀ x i j, 0 ≤ J x i j) ∧
      (∀ x i, ∑ j ∈ range n, J x i j = G x (i+1)-G x i) ∧
      (∀ x j, ∑ i ∈ range n, J x i j = H x (j+1)-H x j) ∧
      (∀ x, 1-3*t/4 ≤ ∑ i ∈ range n, ∑ j ∈ range n, if i ≤ j then J x i j else 0) ∧
      1-3*t/4 ≤ ∑ x, p x * (∑ i ∈ range n, ∑ j ∈ range n,
        if i ≤ j then J x i j else 0) := by
  intro d H G
  have ht1 : t < 1 := by
    by_contra! hh
    have q := one_le_pow₀ hh (n:=3)
    linarith
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h4 : (r:ℝ) ≤ 4 := by exact_mod_cast hr'
  have hd : 0 ≤ d := by unfold d; exact div_nonneg (mul_nonneg (by linarith) ht.le) (by norm_num)
  have hd1 : d < 1 := by unfold d; nlinarith
  have up (i : ℕ) : 0 ≤ u i := by simpa only [u₀] using mu (Nat.zero_le i)
  have fp (x : I) (i : ℕ) : 0 ≤ F x i := by simpa only [f₀] using mf x (Nat.zero_le i)
  let w (i : ℕ) := if u i ≤ d then (0:ℝ) else 1-d/u i
  have wp (i : ℕ) : 0 ≤ w i := by
    unfold w
    split_ifs with h
    · exact le_rfl
    · have hu : 0 < u i := by linarith
      exact sub_nonneg.mpr ((div_le_one hu).mpr (by linarith))
  have mw : Monotone w := by
    intro i j hij
    by_cases h : u i ≤ d
    · have e : w i = 0 := if_pos h
      rw [e]
      exact wp _
    have v := mu hij
    have hu : 0 < u i := by linarith
    have hj : ¬ u j ≤ d := by linarith
    simp only [w,if_neg h,if_neg hj]
    linarith only [div_le_div_of_nonneg_left hd hu v]
  have good (x : I) : Monotone (H x) ∧ H x 0 = 0 ∧ H x n = 1 := by
    refine ⟨?_,?_,?_⟩
    · intro i j hij
      exact add_le_add (min_le_min (mu hij) le_rfl)
        (mul_le_mul (mw hij) (mf x hij) (fp x i) (wp j))
    · simp [H,u₀,hd]
    · simp only [H,un,fn,if_neg (not_le.mpr hd1), min_eq_right hd1.le,
        div_one,mul_one]
      ring
  refine ⟨good,?_,?_⟩
  · intro i
    change ∑ x, p x * (min (u i) d + w i * F x i) = u i
    simp_rw [mul_add, mul_left_comm (p _) (w i) _]
    rw [sum_add_distrib,← sum_mul, ← mul_sum, cal i,ps,one_mul]
    unfold w
    split_ifs with h
    · simp [min_eq_left h]
    · have hu : 0 < u i := by linarith
      rw [min_eq_right (le_of_not_ge h)]
      field_simp
      ring
  · have gg (x : I) : Monotone (G x) := by
      intro i j h
      exact mul_le_mul (pow_le_pow_left₀ (fp x i) (mf x h) _)
        (pow_le_pow_left₀ (up i) (mu h) _) (pow_nonneg (up i) _) (pow_nonneg (fp x j) _)
    have allJ (x : I) := condorcet_oblivious_cdf_transport n (G x) (H x) (3*t/4)
      (by positivity) (by linarith) (gg x) (good x).1
      (by simp [G,f₀,zero_pow (Nat.ne_of_gt hr)]) (good x).2.1
      (by simp [G,fn,un]) (good x).2.2
      (fun i => condorcet_oblivious_hidden_cut t ht hc r hr hr' (u i) (F x i) (up i) (fp x i))
    choose J hJ using allJ
    refine ⟨J,fun x => (hJ x).1,fun x => (hJ x).2.1,fun x => (hJ x).2.2.1,
      fun x => (hJ x).2.2.2,?_⟩
    calc
      _ = ∑ x, p x * (1-3*t/4) := by rw [← sum_mul,ps,one_mul]
      _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hJ x).2.2.2 (hp x)
