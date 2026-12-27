import AFTD.Prelude

/-!
# condorcet_oblivious_renewal_identity

Topic: social_choice   Node: 94b28b918b89

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates the separate question on fixed sampling recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/weights.md and experiments 83761–63, 83765. For background on binary renewal correlations see https://arxiv.org/abs/2108.11293. For a related scalar positivity argument see https://www.math.ru.nl/~mueger/CA-notes.pdf#page=146. This step concerns restricted rules and auxiliary sequences.

Let h,z be real and p,q sequences in a complete real normed commutative algebra with p_0=h·1 and q_0=0. Assume the series P and Q with terms z^n p_n and z^n q_n are absolutely summable. With c_n the sum of q_i p_(n−i) for i from zero through n, suppose q_(n+1)+c_n−c_(n+1)=(1−h)(p_(n+1)−h p_n) for all natural n. Then Q(1+(z−1)P)=(1−h)((1−hz)P−h·1).
-/

open Finset Filter
open scoped Topology NNReal BoundedContinuousFunction
set_option maxHeartbeats 4800000

theorem condorcet_oblivious_renewal_identity
    {E : Type} [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (h z : ℝ) (p q : ℕ → E)
    (p0 : p 0 = h • (1 : E)) (q0 : q 0 = 0)
    (hp : Summable (fun n : ℕ => ‖z^n • p n‖))
    (hq : Summable (fun n : ℕ => ‖z^n • q n‖))
    (hrec : ∀ n : ℕ, q (n+1) + (∑ i ∈ range (n+1), q i * p (n-i)) -
      (∑ i ∈ range (n+2), q i * p (n+1-i)) = (1-h) • (p (n+1)-h • p n)) :
    let P := ∑' i : ℕ, z^i • p i
    let Q := ∑' i : ℕ, z^i • q i
    Q * (1+(z-1) • P) = (1-h) • ((1-h*z) • P - h • (1:E)) := by
  intro P Q
  let c (n : ℕ) := ∑ i ∈ range (n+1), q i * p (n-i)
  have c0 : c 0 = 0 := by simp [c,q0]
  have csum : HasSum (fun n : ℕ => z^n • c n) (Q*P) := by
    refine (hasSum_sum_range_mul_of_summable_norm hq hp).congr_fun ?_
    intro n
    unfold c
    rw [Finset.smul_sum]
    apply sum_congr rfl
    intro i hi
    have le : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,←pow_add,Nat.add_sub_of_le le]
  have ps : HasSum (fun n : ℕ => z^n • p n) P := hp.of_norm.hasSum
  have qs : HasSum (fun n : ℕ => z^n • q n) Q := hq.of_norm.hasSum
  have tail {a : ℕ → E} {u : E} (e : HasSum (fun n : ℕ => z^n • a n) u) :
      HasSum (fun n : ℕ => z^(n+1) • a (n+1)) (u-a 0) := by
    simpa using (hasSum_nat_add_iff' 1).mpr e
  have left := ((tail qs).add (csum.const_smul z)).sub (tail csum)
  have right := ((tail ps).sub (ps.const_smul (h*z))).const_smul (1-h)
  have eq : Q-q 0 + z • (Q*P) - (Q*P-c 0) =
      (1-h) • (P-p 0 - (h*z) • P) := by
    refine left.unique (right.congr_fun ?_)
    intro n
    have e : q (n+1) + c n - c (n+1) = (1-h) • (p (n+1)-h • p n) := hrec n
    have a := congrArg (fun y : E => z^(n+1) • y) e
    rw [smul_sub,smul_add,smul_comm _ (1-h),smul_sub] at a
    simpa only [smul_smul,pow_succ,mul_comm,mul_left_comm,mul_assoc] using a
  rw [c0,q0,p0] at eq
  rw [mul_add,mul_one,mul_smul_comm,sub_smul,one_smul,sub_smul,one_smul]
  simp only [sub_zero] at eq
  convert eq using 1 <;> module
