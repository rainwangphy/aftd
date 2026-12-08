import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# bounded_degree_ramsey_arithmetic_bound

Topic: combinatorics   Node: 183576cf35ec

Provenance: helper lemma. arXiv:2612.02508, Eq. (3) -- Smallest Counterexamples for Target Ramsey Numbers

For any natural numbers n and D with 1 ≤ D, setting q = D^2 + 1 and r = n / q, we have q * ((n - r) * (n - r - 1) + D * r * (D * r + 1)) ≤ D^2 * n^2.
-/

lemma bounded_degree_ramsey_arithmetic_bound_mul_sub_one_cast (n r : ℕ) (hrn : r ≤ n) :
    ((n - r : ℕ) : ℤ) * (((n - r - 1 : ℕ) : ℤ)) = ((n : ℤ) - (r : ℤ)) * (((n : ℤ) - (r : ℤ)) - 1) := by
  have h : ((n - r : ℕ) : ℤ) = (n : ℤ) - (r : ℤ) := Nat.cast_sub hrn
  cases hnr : n - r with
  | zero =>
    have : (n : ℤ) - (r : ℤ) = 0 := by omega
    simp [this]
  | succ k =>
    have hk : (n : ℤ) - (r : ℤ) = (k : ℤ) + 1 := by
      have : ((n - r : ℕ) : ℤ) = (k : ℤ) + 1 := by rw [hnr]; push_cast; rfl
      linarith
    rw [hk]
    have : k + 1 - 1 = k := rfl
    rw [this]
    push_cast
    ring

lemma bounded_degree_ramsey_arithmetic_bound_identity (N d Q R S : ℤ) (hQ : Q = d ^ 2 + 1) (hN : N = Q * R + S) :
    d ^ 2 * N ^ 2 - Q * ((N - R) * (N - R - 1) + d * R * (d * R + 1)) =
      Q * d * (d - 1) * R + S * (Q - S) := by
  subst hQ hN
  ring

/-- Arithmetic optimization bound: (D^2 + 1) * ((n - r)(n - r - 1) + Dr(Dr + 1)) ≤ D^2 * n^2 for r = n / (D^2 + 1). -/
theorem bounded_degree_ramsey_arithmetic_bound (n D : ℕ) (hD : 1 ≤ D) :
    let q := D ^ 2 + 1
    let r := n / q
    q * ((n - r) * (n - r - 1) + D * r * (D * r + 1)) ≤ D ^ 2 * n ^ 2 := by
  intro q r
  set s := n % q
  have hq_pos : 0 < q := by
    change 0 < D ^ 2 + 1
    omega
  have hs_lt : s < q := Nat.mod_lt n hq_pos
  have hn_div : n = q * r + s := (Nat.div_add_mod n q).symm
  have hrn : r ≤ n := Nat.div_le_self n q
  have h_lhs : ((q * ((n - r) * (n - r - 1) + D * r * (D * r + 1)) : ℕ) : ℤ) =
      (q : ℤ) * (((n : ℤ) - (r : ℤ)) * (((n : ℤ) - (r : ℤ)) - 1) +
        (D : ℤ) * (r : ℤ) * ((D : ℤ) * (r : ℤ) + 1)) := by
    push_cast
    rw [bounded_degree_ramsey_arithmetic_bound_mul_sub_one_cast n r hrn]
  have h_rhs : ((D ^ 2 * n ^ 2 : ℕ) : ℤ) = (D : ℤ) ^ 2 * (n : ℤ) ^ 2 := by push_cast; rfl
  have hQ : (q : ℤ) = (D : ℤ) ^ 2 + 1 := by
    change ((D ^ 2 + 1 : ℕ) : ℤ) = (D : ℤ) ^ 2 + 1
    push_cast
    rfl
  have hN : (n : ℤ) = (q : ℤ) * (r : ℤ) + (s : ℤ) := by exact_mod_cast hn_div
  have hid := bounded_degree_ramsey_arithmetic_bound_identity (n : ℤ) (D : ℤ) (q : ℤ) (r : ℤ) (s : ℤ) hQ hN
  have hdiff : 0 ≤ (q : ℤ) * (D : ℤ) * ((D : ℤ) - 1) * (r : ℤ) + (s : ℤ) * ((q : ℤ) - (s : ℤ)) := by
    have hd1 : 0 ≤ (D : ℤ) - 1 := by omega
    have hQS : 0 ≤ (q : ℤ) - (s : ℤ) := by omega
    positivity
  have hle_z : ((q * ((n - r) * (n - r - 1) + D * r * (D * r + 1)) : ℕ) : ℤ) ≤ ((D ^ 2 * n ^ 2 : ℕ) : ℤ) := by
    rw [h_lhs, h_rhs]
    linarith [hid, hdiff]
  exact Nat.cast_le.mp hle_z
