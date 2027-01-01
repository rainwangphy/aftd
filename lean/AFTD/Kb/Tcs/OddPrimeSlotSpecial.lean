import AFTD.Prelude

/-!
# odd_prime_slot_special

Topic: graphs   Node: 25ffcc80ce10

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. An exact comparison on short intervals of odd cofactors.

For real q ≥ 2, m ≥ q, 0 < d ≤ q(m+1), S ≥ 0 and any real L, we have d((1+2S)/(qm) + L/q − 1/q² − L²) < (1+1/q+S)².
-/

theorem odd_prime_slot_special {d q m S L : ℝ} (qd : 2 ≤ q) (qm : q ≤ m)
    (dp : 0 < d) (dm : d ≤ q*(m+1)) (ss : 0 ≤ S) :
    d * ((1+2*S)/(q*m) + L/q - 1/q^2 - L^2) < (1 + (1/q + S))^2 := by
  have qp : 0 < q := by linarith only [qd]
  have mp : 0 < m := qp.trans_le qm
  have ratio : d/(q*m) ≤ 1+1/q := by
    apply (div_le_iff₀ (mul_pos qp mp)).mpr
    refine dm.trans ?_
    calc
      q*(m+1) = q*m+q := by ring
      _ ≤ q*m+m := add_le_add le_rfl qm
      _ = (1+1/q)*(q*m) := by field_simp
  have den : 1/(q*m) ≤ 1/q^2 := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left qm qp.le
  have loss : L/q - 1/q^2 - L^2 ≤ -(3/4)*(1/q^2) := by
    field_simp
    linarith only [sq_nonneg (2*L*q-1)]
  have reduction : (1+2*S)/(q*m) + L/q - 1/q^2 - L^2 ≤ (1/4+2*S)/(q*m) := by
    have split : (1+2*S)/(q*m) = (1/4+2*S)/(q*m) + (3/4)*(1/(q*m)) := by ring
    linarith only [split,loss,den]
  calc
    _ ≤ d*((1/4+2*S)/(q*m)) := mul_le_mul_of_nonneg_left reduction dp.le
    _ = (1/4+2*S)*(d/(q*m)) := by ring
    _ ≤ (1/4+2*S)*(1+1/q) := mul_le_mul_of_nonneg_left ratio (by positivity)
    _ < _ := by
      linarith only [sq_nonneg S,sq_nonneg (1/q),show 0 < 1/q by positivity]
