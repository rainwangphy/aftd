import AFTD.Prelude

/-!
# ball_expansion_inverse_power

Topic: combinatorics   Node: 4dc286cc0463

Provenance: helper lemma. Explicit centre for the dilation bound in OP-4871. Compare On some covering and intersection properties in Minkowski spaces, Theorem 1, for the classical expansion inequality. Here a direct inverse-power formula treats the number of balls without any dimension hypothesis.

For n at least two balls in a real normed space with positive radii r i and centres c i satisfying the pairwise distance bounds by sums of radii, take weights equal to the reciprocals of r i to the power n/2. The normalized weighted average z of the centres satisfies n times its distance from each centre at most (2n−2) times that radius.
-/

theorem ball_expansion_inverse_power (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (hn : 2 ≤ n) (c : Fin n → E) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hp : ∀ i j, ‖c i - c j‖ ≤ r i + r j) :
    let w := fun i => ((r i) ^ ((n : ℝ) / 2))⁻¹
    let z := (∑ j, w j)⁻¹ • (∑ j, w j • c j)
    ∀ i, (n : ℝ) * ‖z - c i‖ ≤ (2 * (n : ℝ) - 2) * r i := by
  intro w z
  let p := (n : ℝ) / 2
  have hp1 : 1 ≤ p := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    unfold p
    linarith
  have pp : 0 < p := by linarith
  have wp (i) : 0 < w i := inv_pos.mpr (Real.rpow_pos_of_pos (hr i) _)
  let W := ∑ j, w j
  have Wp : 0 < W := Finset.sum_pos (fun j _ => wp j)
    ⟨⟨0,by omega⟩, Finset.mem_univ _⟩
  intro i
  have hwi (j) : p * (r i + r j) * w j ≤ (2*p-1)*r i*w j + r i*w i := by
    have hi := hr i
    have hj := hr j
    have h := one_add_mul_self_le_rpow_one_add
      (show -1 ≤ r j / r i - 1 by linarith [div_pos hj hi]) hp1
    rw [add_sub_cancel,Real.div_rpow hj.le hi.le] at h
    have ui := Real.rpow_pos_of_pos hi p
    have uj := Real.rpow_pos_of_pos hj p
    change p * (r i + r j) * (r j ^ p)⁻¹ ≤
      (2*p-1)*r i*(r j ^ p)⁻¹ + r i*(r i ^ p)⁻¹
    field_simp at h ⊢
    linarith
  have each (j) : p * ‖w j • (c j - c i)‖ ≤
      (2*p-1)*r i*w j + r i*w i - (if j = i then (n:ℝ)*r i*w i else 0) := by
    by_cases e : j = i
    · subst j
      rw [if_pos rfl,sub_self,smul_zero,norm_zero]
      unfold p
      exact le_of_eq (by ring)
    rw [if_neg e, sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (wp j),norm_sub_rev]
    calc
      _ ≤ p * (w j * (r i + r j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hp i j) (wp j).le) pp.le
      _ = p * (r i + r j) * w j := by ring
      _ ≤ _ := hwi j
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at b
  have id : W • (z - c i) = ∑ j, w j • (c j - c i) := by
    change W • (W⁻¹ • (∑ j, w j • c j) - c i) = _
    rw [smul_sub, smul_inv_smul₀ Wp.ne']
    simp only [W, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
  have t := mul_le_mul_of_nonneg_left
    (norm_sum_le Finset.univ (fun j => w j • (c j - c i))) pp.le
  rw [← id,norm_smul,Real.norm_eq_abs,abs_of_pos Wp] at t
  have key : p * (W * ‖z - c i‖) ≤ (2*p-1)*r i*W := by
    exact t.trans (b.trans (le_of_eq (by unfold W; ring)))
  apply le_of_mul_le_mul_left _ Wp
  unfold p at key
  linarith only [key]
