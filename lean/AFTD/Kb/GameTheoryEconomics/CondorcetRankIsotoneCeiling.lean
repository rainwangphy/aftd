import AFTD.Prelude

/-!
# condorcet_rank_isotone_ceiling

Topic: social_choice   Node: 43a768e56a2a

Provenance: helper lemma. OP-4157, IN-2610. A constraint on attempts to preserve association by increasing rank kernels for the four-seat problem in https://hexagonmath.org/pdf/2611.00898v1. The linear programs in 74946 motivated this test.

Let d be the maximum law of four independent uniforms on n ordered ranks, starting at zero. Given maximum i let H i j be nonnegative conditional upper tails for a uniform output. If H j j never exceeds H i j for i at least j, the probability of matching or beating the input maximum is at most 2/5 + 3/(4n). This applies to stochastically increasing responses.
-/

set_option maxHeartbeats 1000000

theorem condorcet_rank_isotone_ceiling
    (n : ℕ) (hn : 0 < n) (d : ℕ → ℝ) (H : ℕ → ℕ → ℝ)
    (pos : ∀ i < n, 0 ≤ d i)
    (tail : ∀ j ≤ n, (∑ i ∈ Finset.Ico j n, d i) = 1-((j:ℝ)/n)^4)
    (unit : ∀ j < n, (∑ i ∈ Finset.range n, d i * H i j) = 1-(j:ℝ)/n)
    (hp : ∀ i < n, ∀ j < n, 0 ≤ H i j)
    (mono : ∀ i < n, ∀ j ≤ i, H j j ≤ H i j) :
    (∑ i ∈ Finset.range n, d i * H i i) ≤ 2/5+3/(4*(n:ℝ)) := by
  have hn' : (0:ℝ)<n := by positivity
  let t := fun i : ℕ => (i:ℝ)/n
  have s (j : ℕ) (hj : j < n) : (∑ i ∈ Finset.Ico j n, d i) =
      d j + ∑ i ∈ Finset.Ico (j+1) n, d i :=
    by
      have e := Finset.sum_range_add_sum_Ico d hj.le
      have k := Finset.sum_range_add_sum_Ico d hj
      rw [Finset.sum_range_succ] at k
      linarith
  have eq (j : ℕ) (hj : j < n) : d j = t (j+1)^4 - t j^4 := by
    have h := s j hj
    rw [tail _ hj.le,tail _ hj] at h
    unfold t
    linarith
  have cost (j : ℕ) (hj : j<n) : d j * H j j ≤
      (1+3/(4*(n:ℝ)))*d j-(3/5)*(t (j+1)^5-t j^5) := by
    have cap : (1-t j^4)*H j j ≤ 1-t j := by
      unfold t
      rw [←tail _ hj.le,←unit j hj,Finset.sum_mul]
      refine (Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (mono i (Finset.mem_Ico.mp hi).2 j (Finset.mem_Ico.mp hi).1)
          (pos i (Finset.mem_Ico.mp hi).2)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
        (fun i hi _ => mul_nonneg (pos i (Finset.mem_range.mp hi)) (hp i (Finset.mem_range.mp hi) j hj))
    have lo : 0 ≤ t j := by unfold t; positivity
    have hi : t j < 1 := (div_lt_one hn').mpr (by exact_mod_cast hj)
    have top : H j j ≤ 1-3/4*t j := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr (pow_lt_one₀ lo hi (by decide : (4:ℕ) ≠ 0)))
      linarith only [cap, show 0 ≤ t j*(1-t j)^2*(1+2*t j+3*t j^2) by positivity]
    have b : t (j+1)= t j+1/(n:ℝ) := by simp [t,add_div]
    have b0 : 0 ≤ t (j+1) := by rw [b]; positivity
    have avg : 4*(t (j+1)^5-t j^5) ≤ 5*t (j+1)*d j := by
      rw [eq j hj]
      linarith only [show 0 ≤ (t (j+1)-t j)^2*
        (t (j+1)^3+2*t j*t (j+1)^2+3*t j^2*t (j+1)+4*t j^3) by positivity]
    have price := mul_le_mul_of_nonneg_left top (pos j hj)
    rw [show 3/(4*(n:ℝ))=3/4*(1/(n:ℝ)) by ring]
    rw [b] at avg ⊢
    linarith only [avg,price]
  have bound := Finset.sum_le_sum (s:=Finset.range n) (fun j hj => cost j (Finset.mem_range.mp hj))
  rw [Finset.sum_sub_distrib, ←Finset.mul_sum, ←Finset.mul_sum,
      Finset.sum_range_sub (fun j => t j^5)] at bound
  have full : (∑ i ∈ Finset.range n, d i)=1 := by simpa using tail 0 (Nat.zero_le _)
  rw [full,show t n=1 by exact div_self hn'.ne',show t 0=0 by simp [t]] at bound
  linarith
