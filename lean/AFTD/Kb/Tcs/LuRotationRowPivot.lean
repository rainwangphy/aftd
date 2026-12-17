import AFTD.Prelude
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuTernaryMultiplier

/-!
# lu_rotation_row_pivot

Topic: graphs   Node: 3e773aa0414a

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. The two-line criterion in In2157/Notes.md, experiments 65212 and 65221.

The second pivot at a turn cannot vanish if the row after transport has the required direction modulo f but is separate from the next top row (R,T) at zero. For a degree 2k modulus, P,E,T have degree at most k and R below k. If E loses its degree k coefficient, the displayed cross product has degree below 2k by the product and sum bounds. Its divisibility by f would contradict the nonzero value at zero. Here P=XU−W and E=X(V−tU)−(S−tW).
-/

open Polynomial LUCurve in
private lemma lu_rotation_row_pivot_natDegree_lt_of_low
    {F : Type} [Field F] {p : F[X]} {a : ℕ} (ha : 0 < a) (hp : Low p a) :
    p.natDegree < a := by
  by_cases h0 : p = 0
  · simpa [h0] using ha
  · by_contra h
    have hle : a ≤ p.natDegree := Nat.le_of_not_gt h
    have hc : p.coeff p.natDegree = 0 := hp p.natDegree hle
    rw [coeff_natDegree] at hc
    exact (leadingCoeff_ne_zero.mpr h0) hc

open Polynomial LUCurve in
theorem lu_rotation_row_pivot {F : Type} [Field F] {k : ℕ} (hk : 0 < k)
    {f P E R T : F[X]} (fd : f.natDegree = 2*k)
    (dp : Low P (k+1)) (de : Low E (k+1)) (dr : Low R k) (dt : Low T (k+1))
    {c t : F} (line : f ∣ E*T+(C c*P+(X-C t)*E)*R)
    (sep : (E*T+(C c*P+(X-C t)*E)*R).eval 0 ≠ 0) :
    E.coeff k ≠ 0 := by
  intro hEk
  have hE_low : Low E k := by
    intro i hi
    by_cases hik : i = k
    · subst i; exact hEk
    · exact de i (by omega)
  have hEdeg : E.natDegree < k :=
    lu_rotation_row_pivot_natDegree_lt_of_low hk hE_low
  have hPdeg : P.natDegree < k + 1 :=
    lu_rotation_row_pivot_natDegree_lt_of_low (Nat.succ_pos k) dp
  have hTdeg : T.natDegree < k + 1 :=
    lu_rotation_row_pivot_natDegree_lt_of_low (Nat.succ_pos k) dt
  have hRdeg : R.natDegree < k :=
    lu_rotation_row_pivot_natDegree_lt_of_low hk dr
  have hPle : P.natDegree ≤ k := by omega
  have hTle : T.natDegree ≤ k := by omega
  have hRle : R.natDegree ≤ k - 1 := by omega
  have hEle : E.natDegree ≤ k - 1 := by omega
  have hCmulP : (C c * P).natDegree ≤ k := by
    calc
      (C c * P).natDegree ≤ P.natDegree := natDegree_C_mul_le c P
      _ ≤ k := hPle
  have hXminusC : (X - C t : F[X]).natDegree ≤ 1 := by
    calc
      (X - C t).natDegree ≤ max X.natDegree (C t).natDegree := natDegree_sub_le X (C t)
      _ ≤ 1 := by
        rw [natDegree_C]
        exact max_le natDegree_X_le (Nat.zero_le 1)
  have hXminusCE : ((X - C t : F[X]) * E).natDegree ≤ k := by
    calc
      ((X - C t) * E).natDegree ≤ (X - C t).natDegree + E.natDegree := natDegree_mul_le
      _ ≤ 1 + (k - 1) := add_le_add hXminusC hEle
      _ ≤ k := by omega
  have hQdeg : (C c*P+(X-C t)*E).natDegree ≤ k := by
    calc
      _ ≤ max (C c * P).natDegree ((X - C t) * E).natDegree := natDegree_add_le _ _
      _ ≤ k := max_le hCmulP hXminusCE
  have hET : (E * T).natDegree < 2*k := by
    calc
      (E * T).natDegree ≤ E.natDegree + T.natDegree := natDegree_mul_le
      _ < 2*k := by omega
  have hQR : ((C c*P+(X-C t)*E)*R).natDegree < 2*k := by
    calc
      _ ≤ (C c*P+(X-C t)*E).natDegree + R.natDegree := natDegree_mul_le
      _ ≤ k + (k - 1) := add_le_add hQdeg hRle
      _ < 2*k := by omega
  have hHdeg : (E*T+(C c*P+(X-C t)*E)*R).natDegree < 2*k := by
    calc
      _ ≤ max (E*T).natDegree ((C c*P+(X-C t)*E)*R).natDegree := natDegree_add_le _ _
      _ < 2*k := max_lt hET hQR
  have hzero : E*T+(C c*P+(X-C t)*E)*R = 0 := by
    apply eq_zero_of_dvd_of_natDegree_lt line
    simpa [fd] using hHdeg
  exact sep (by rw [hzero]; simp)
