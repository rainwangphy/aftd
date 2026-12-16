import AFTD.Prelude

/-!
# lu_weighted_prefix_growth

Topic: graphs   Node: 7ad1d679ce4f

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Prescribing both leading coefficient windows over a fixed field. Experiments 63698, 63708, 63812. See lu_many_paired_prime_runs, lu_split_prime_supply, lu_prescribed_root_window.

Let 2≤a and 100(a+r)≤N. A real sequence bounded below by −3 and at least 3/10 when a≤j+1<N has twice the sum of its prefix sums of lengths zero through N−1 strictly greater than 3rN. Compare each prefix of length i to 0.3i−3.3a.
-/

open Finset in
theorem lu_weighted_prefix_growth {a r N : ℕ} (ha : 2≤a) (hl : 100*(a+r)≤N)
    (u : ℕ → ℝ) (lo : ∀ j, -3 ≤ u j)
    (hi : ∀ j, a≤j+1 → j+1<N → (3:ℝ)/10 ≤ u j) :
    3*(r:ℝ)*N < 2 * (∑ i ∈ range N, ∑ j ∈ range i, u j) := by
  have hNpos_nat : 0 < N := by omega
  have hprefix : ∀ i, i < N →
      (3:ℝ)/10 * (i:ℝ) - (33:ℝ)/10 * (a:ℝ) ≤ ∑ j ∈ range i, u j := by
    intro i hiN
    by_cases hle : i ≤ a - 1
    · have hsum : ∑ j ∈ range i, (-3:ℝ) ≤ ∑ j ∈ range i, u j :=
        Finset.sum_le_sum (fun j _ => lo j)
      have hsum' : (-3:ℝ) * (i:ℝ) ≤ ∑ j ∈ range i, u j := by
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using hsum
      have hia_nat : i ≤ a := by omega
      have hia : (i:ℝ) ≤ (a:ℝ) := by exact_mod_cast hia_nat
      nlinarith
    · have hdecomp : i = (a - 1) + (i - (a - 1)) := by omega
      have hfirst : ∑ j ∈ range (a - 1), (-3:ℝ) ≤ ∑ j ∈ range (a - 1), u j :=
        Finset.sum_le_sum (fun j _ => lo j)
      have hfirst' : (-3:ℝ) * ((a - 1 : ℕ):ℝ) ≤ ∑ j ∈ range (a - 1), u j := by
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm] using hfirst
      have hsecond : ∑ k ∈ range (i - (a - 1)), ((3:ℝ)/10) ≤
          ∑ k ∈ range (i - (a - 1)), u ((a - 1) + k) := by
        refine Finset.sum_le_sum ?_
        intro k hk
        have hklt : k < i - (a - 1) := Finset.mem_range.mp hk
        exact hi ((a - 1) + k) (by omega) (by omega)
      have hsecond' : ((3:ℝ)/10) * ((i - (a - 1) : ℕ):ℝ) ≤
          ∑ k ∈ range (i - (a - 1)), u ((a - 1) + k) := by
        simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm,
          mul_left_comm, mul_assoc] using hsecond
      have htotal := add_le_add hfirst' hsecond'
      have hsumsplit : ∑ j ∈ range i, u j =
          ∑ j ∈ range (a - 1), u j + ∑ k ∈ range (i - (a - 1)), u ((a - 1) + k) := by
        calc
          ∑ j ∈ range i, u j = ∑ j ∈ range ((a - 1) + (i - (a - 1))), u j :=
            congrArg (fun n : ℕ => ∑ j ∈ range n, u j) hdecomp
          _ = ∑ j ∈ range (a - 1), u j + ∑ k ∈ range (i - (a - 1)), u ((a - 1) + k) :=
            Finset.sum_range_add u (a - 1) (i - (a - 1))
      rw [hsumsplit]
      have hcast_decomp : (i:ℝ) = ((a - 1 : ℕ):ℝ) + ((i - (a - 1) : ℕ):ℝ) := by
        exact_mod_cast hdecomp
      have hcast_a_nat : (a - 1) + 1 = a := by omega
      have hcast_a : ((a - 1 : ℕ):ℝ) + 1 = (a:ℝ) := by
        exact_mod_cast hcast_a_nat
      nlinarith
  have hsum_ineq :
      ∑ i ∈ range N, ((3:ℝ)/10 * (i:ℝ) - (33:ℝ)/10 * (a:ℝ)) ≤
        ∑ i ∈ range N, ∑ j ∈ range i, u j := by
    exact Finset.sum_le_sum (fun i hiMem => hprefix i (Finset.mem_range.mp hiMem))
  have hNpos : (0:ℝ) < (N:ℝ) := by exact_mod_cast hNpos_nat
  have hN1 : 1 ≤ N := by omega
  have hsum_i_mul2_nat : (∑ i ∈ range N, i) * 2 = N * (N - 1) :=
    Finset.sum_range_id_mul_two N
  have hcast_sum_i : (∑ i ∈ range N, (i:ℝ)) * 2 = (N:ℝ) * ((N:ℝ) - 1) := by
    have h := congrArg (fun n : ℕ => (n:ℝ)) hsum_i_mul2_nat
    rw [Nat.cast_mul, Nat.cast_mul] at h
    rw [Nat.cast_sum] at h
    norm_num at h
    have hsub : ((N - 1 : ℕ):ℝ) = (N:ℝ) - 1 := by
      rw [Nat.cast_sub hN1]
      norm_num
    rw [hsub] at h
    linarith
  have hsum_i : ∑ i ∈ range N, (i:ℝ) = (N:ℝ) * ((N:ℝ) - 1) / 2 := by
    linarith
  have hlhs_eq : ∑ i ∈ range N, ((3:ℝ)/10 * (i:ℝ) - (33:ℝ)/10 * (a:ℝ)) =
      (3:ℝ)/10 * ((N:ℝ) * ((N:ℝ) - 1) / 2) - (N:ℝ) * ((33:ℝ)/10 * (a:ℝ)) := by
    rw [Finset.sum_sub_distrib]
    rw [← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum_i]
  have hsum_lb :
      (3:ℝ)/10 * ((N:ℝ) * ((N:ℝ) - 1) / 2) - (N:ℝ) * ((33:ℝ)/10 * (a:ℝ)) ≤
        ∑ i ∈ range N, ∑ j ∈ range i, u j := by
    rw [← hlhs_eq]
    exact hsum_ineq
  have haR : (2:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
  have hrR : (0:ℝ) ≤ (r:ℝ) := by positivity
  have hNgeR : (100:ℝ) * ((a:ℝ) + (r:ℝ)) ≤ (N:ℝ) := by exact_mod_cast hl
  have hbracket : (3:ℝ) * (r:ℝ) <
      (3:ℝ)/10 * ((N:ℝ) - 1) - (33:ℝ)/5 * (a:ℝ) := by
    nlinarith
  have hmul : (3:ℝ) * (r:ℝ) * (N:ℝ) <
      ((3:ℝ)/10 * ((N:ℝ) - 1) - (33:ℝ)/5 * (a:ℝ)) * (N:ℝ) := by
    exact mul_lt_mul_of_pos_right hbracket hNpos
  have hrewrite :
      ((3:ℝ)/10 * ((N:ℝ) - 1) - (33:ℝ)/5 * (a:ℝ)) * (N:ℝ) =
        2 * ((3:ℝ)/10 * ((N:ℝ) * ((N:ℝ) - 1) / 2) - (N:ℝ) * ((33:ℝ)/10 * (a:ℝ))) := by
    ring
  rw [hrewrite] at hmul
  linarith
