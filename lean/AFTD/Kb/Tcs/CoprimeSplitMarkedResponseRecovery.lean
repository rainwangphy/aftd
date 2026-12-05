import AFTD.Prelude

/-!
# coprime_split_marked_response_recovery

Topic: graphs   Node: 8fae53230e85

Provenance: helper lemma. Coprime split criterion for the one-cut reconstruction route toward arXiv:2612.02091v1, Conjecture 4.4.

Let P and Q be polynomials in the edge-weight shift with polynomial coefficients in the shifted terminal activity. Suppose their constant edge-shift coefficients are the geometric sums of coprime positive lengths k and l. If QA+PB vanishes and every nonzero edge-shift coefficient of A has activity degree strictly below k minus one, both marked factors vanish. Only k is required to be positive.
-/

open Finset Polynomial

namespace AnchorSplit

noncomputable def geom (n : ℕ) : ℚ[X] := ∑ i ∈ range n, X ^ i

private theorem geom_add (m n : ℕ) : geom (m+n) = geom m + X^m * geom n := by
  simp [geom, sum_range_add, mul_sum, pow_add]

private theorem geom_coprime (m n : ℕ) (hc : m.Coprime n) :
    IsCoprime (geom m) (geom n) := by
  by_cases hm : m = 0
  · subst m
    have hn : n = 1 := by simpa using hc
    simpa [hn, geom] using (isCoprime_one_right (x := (0 : ℚ[X])))
  by_cases hn : n = 0
  · subst n
    have hm : m = 1 := by simpa using hc
    simpa [hm, geom] using (isCoprime_one_left (x := (0 : ℚ[X])))
  by_cases h : m ≤ n
  · have hrec := geom_coprime m (n-m) ((Nat.coprime_sub_self_right h).mpr hc)
    have eqn : geom n = geom (n-m) + X^(n-m) * geom m := by
      rw [← geom_add, Nat.sub_add_cancel h]
    rw [eqn]
    exact hrec.add_mul_right_right _
  · have h' : n ≤ m := by omega
    have hrec := geom_coprime (m-n) n ((Nat.coprime_sub_self_left h').mpr hc)
    have eqm : geom m = geom (m-n) + X^(m-n) * geom n := by
      rw [← geom_add, Nat.sub_add_cancel h']
    rw [eqm]
    exact hrec.add_mul_right_left _
termination_by m + n
decreasing_by all_goals omega

private theorem geom_coeff (n i : ℕ) : (geom n).coeff i = if i < n then 1 else 0 := by
  classical
  simp [geom, coeff_X_pow]

private theorem geom_deg (n : ℕ) (hn : 0 < n) : (geom n).natDegree = n-1 := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [geom_coeff, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    simp [geom_coeff, show n-1 < n by omega]

private theorem vanishing_low_coeff_product (A B : (ℚ[X])[X]) (n : ℕ)
    (h : ∀ j < n, B.coeff j = 0) : (A*B).coeff n = A.coeff 0 * B.coeff n := by
  rw [coeff_mul]
  apply Finset.sum_eq_single (0,n)
  · intro ij hij ne
    have hv : ij.1 + ij.2 = n := by simpa using hij
    have H : ij.2 < n := by
      by_contra hn
      apply ne
      exact Prod.ext (by simp only [Prod.fst]; omega) (by simp only [Prod.snd]; omega)
    simp [h _ H]
  · simp

end AnchorSplit

open Finset Polynomial AnchorSplit in
theorem coprime_split_marked_response_recovery
    (k l : ℕ) (hk : 0 < k) (hc : k.Coprime l)
    (P Q A B : (ℚ[X])[X])
    (hP : P.coeff 0 = geom k) (hQ : Q.coeff 0 = geom l)
    (hA : ∀ n, A.coeff n ≠ 0 → (A.coeff n).natDegree < k-1)
    (hid : Q*A + P*B = 0) : A = 0 ∧ B = 0 := by
  have hboth (n : ℕ) : A.coeff n = 0 ∧ B.coeff n = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have h := congrArg (fun R : (ℚ[X])[X] => R.coeff n) hid
      simp only [coeff_add, coeff_zero] at h
      rw [vanishing_low_coeff_product Q A n (fun j hj => (ih j hj).1),
          vanishing_low_coeff_product P B n (fun j hj => (ih j hj).2), hP, hQ] at h
      have hd : geom k ∣ geom l * A.coeff n := by
        use -B.coeff n
        linear_combination h
      have ha : A.coeff n = 0 := by
        by_contra hne
        have hdiv := (geom_coprime k l hc).dvd_of_dvd_mul_left hd
        have hge := natDegree_le_of_dvd hdiv hne
        rw [geom_deg k hk] at hge
        exact (not_lt_of_ge hge) (hA n hne)
      have hp : geom k ≠ 0 := fun h0 => by
        have hh := congrArg (fun R : ℚ[X] => R.coeff 0) h0
        simp [geom_coeff, hk] at hh
      rw [ha, mul_zero, zero_add] at h
      exact ⟨ha, (mul_eq_zero.mp h).resolve_left hp⟩
  exact ⟨Polynomial.ext fun n => by simpa using (hboth n).1,
    Polynomial.ext fun n => by simpa using (hboth n).2⟩
