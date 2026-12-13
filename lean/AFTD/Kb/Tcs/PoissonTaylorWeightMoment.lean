import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonTaylorWeight

/-!
# poisson_taylor_weight_moment

Topic: online_algorithms   Node: da995a232add

Provenance: helper lemma. step towards prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting

The Taylor weights reproduce the Poisson(a) binomial moments: for s < t, the weighted sum of binomial(j,s) over the weights of the degree-(t−1) Taylor polynomial equals a^s/s!. In particular (s = 0) the weights sum to 1.
-/

open Finset
set_option maxHeartbeats 1200000

/-- The truncated Taylor weights have binomial moments a^s/s! for all s < t. -/
theorem poisson_taylor_weight_moment (t s : ℕ) (a : ℝ) (hs : s < t) :
    ∑ j ∈ Finset.range t, poisson_taylor_weight t a j * (j.choose s : ℝ)
      = a ^ s / (s.factorial : ℝ) := by
  let f (i j : ℕ) := a^i/(i.factorial : ℝ) * (-1:ℝ)^(i-j) * (i.choose j : ℝ)
  have full (j : ℕ) : poisson_taylor_weight t a j = ∑ i ∈ range t, f i j := by
    apply sum_subset (show Icc j (t-1) ⊆ range t by intro i; simp; omega)
    intro i hi h
    simp only [mem_range,mem_Icc] at hi h
    simp [Nat.choose_eq_zero_of_lt (show i < j by omega)]
  simp_rw [full,sum_mul]
  rw [sum_comm, sum_eq_single_of_mem s (mem_range.mpr hs)]
  · rw [sum_eq_single_of_mem s (mem_range.mpr hs)]
    · simp [f]
    intro j _ hj
    rcases lt_or_gt_of_ne hj with h|h
    · simp [Nat.choose_eq_zero_of_lt h]
    · simp [f,Nat.choose_eq_zero_of_lt h]
  intro i hi ine
  have il := mem_range.mp hi
  by_cases h : i < s
  · refine sum_eq_zero fun j _ => ?_
    by_cases h' : j < s
    · simp [Nat.choose_eq_zero_of_lt h']
    · simp [f,Nat.choose_eq_zero_of_lt (show i < j by omega)]
  have hsub : Ico s (i+1) ⊆ range t := by intro k; simp; omega
  rw [← sum_subset hsub (f:=fun j => f i j * (j.choose s:ℝ)) (by
    intro j _ jn
    simp only [mem_Ico] at jn
    by_cases h' : j < s
    · simp [Nat.choose_eq_zero_of_lt h']
    · simp [f,Nat.choose_eq_zero_of_lt (show i < j by omega)])]
  rw [sum_Ico_eq_sum_range, show i+1-s=i-s+1 by omega]
  have hz : ∑ m ∈ range (i-s+1), (-1:ℝ)^m*((i-s).choose m:ℝ)=0 := by
    exact_mod_cast Int.alternating_sum_range_choose_of_ne (show i-s ≠ 0 by omega)
  rw [← sum_range_reflect (fun j => f i (s+j) * ((s+j).choose s:ℝ))]
  calc
    _ = (a^i/(i.factorial : ℝ)*(i.choose s : ℝ)) *
        ∑ m ∈ range (i-s+1), (-1:ℝ)^m*((i-s).choose m:ℝ) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      simp only [mem_range] at hj
      have he : s + (i-s+1-1-j) = i-j := by omega
      rw [he]
      have key := Nat.choose_mul (n:=i) (k:=i-j) (s:=s) (by omega)
      rw [show i-j-s=i-s-j by omega, Nat.choose_symm (show j ≤ i-s by omega)] at key
      have ke : (i.choose (i-j):ℝ) * ((i-j).choose s:ℝ) = (i.choose s:ℝ) * ((i-s).choose j:ℝ) := by exact_mod_cast key
      dsimp [f]
      rw [show i-(i-j)=j by omega]
      linear_combination a^i/(i.factorial:ℝ)*(-1:ℝ)^j*ke
    _ = 0 := by rw [hz,mul_zero]
