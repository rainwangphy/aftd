import AFTD.Prelude
import AFTD.Kb.Tcs.QubitDiagonalReadoutOfCutBound
import AFTD.Kb.Tcs.ComplexSkewThreeOpNormSq
import AFTD.Kb.Tcs.MatrixCoordinateCutSingletonSq
import AFTD.Kb.Tcs.MatrixCoordinateCutRatio
import AFTD.Kb.Tcs.MatrixCoordinateCut
import AFTD.Kb.Tcs.IsPovm
import AFTD.Kb.Tcs.MatrixIsometry
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.QubitDiagonalCompressionDeterminant
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# qubit_diagonal_three_matches_skew_minimum

Topic: quantum   Node: 23eee921fe4a

Provenance: original. Related work: OP-4063, proposed here. Related work includes the scalar compression threshold in arXiv:2612.14414, Theorem 1 and Corollary 2, and the feedback fidelity formula in quant-ph/0403092, Proposition 4.

Two minima in dimension three are both attained and equal to √(2/3). The first minimizes matrix_coordinate_cut_ratio S over nonzero complex 3 by 3 matrices with Sᵀ = −S for ordinary transpose. The second minimizes qubit_measurement_coherence E true divided by qubit_measurement_coherence E false over three-outcome POVMs E on three complex levels with positive denominator and diagonal effects E i = diag(p i j) for a real 3 by 3 array p with entries in [0,1].
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder
set_option maxHeartbeats 3000000

theorem skew_three_coordinate_cut_minimum :
    IsLeast {r : ℝ | ∃ S : Matrix (Fin 3) (Fin 3) ℂ,
      S ≠ 0 ∧ Sᵀ = -S ∧ r = matrix_coordinate_cut_ratio S} (Real.sqrt (2 / 3)) := by
  have hroot : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have lower (S : Matrix (Fin 3) (Fin 3) ℂ) (hn : S ≠ 0) (hs : Sᵀ = -S) :
      Real.sqrt (2 / 3) ≤ matrix_coordinate_cut_ratio S := by
    have h (i j : Fin 3) : S j i = - S i j := congrArg (fun M => M i j) hs
    have hd (i : Fin 3) : S i i = 0 := by
      have : 2 * S i i = 0 := by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact h i i
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    let m := Finset.univ.sup' Finset.univ_nonempty fun A => ‖matrix_coordinate_cut S A‖
    have le (i : Fin 3) : ‖matrix_coordinate_cut S {i}‖ ≤ m :=
      Finset.le_sup' (fun A => ‖matrix_coordinate_cut S A‖) (Finset.mem_univ _)
    have hm : 0 ≤ m := (norm_nonneg _).trans (le 0)
    have hb (i : Fin 3) : (∑ j, Complex.normSq (S i j)) ≤ m ^ 2 := by
      rw [← matrix_coordinate_cut_singleton_sq S i (hd i)]
      exact pow_le_pow_left₀ (norm_nonneg _) (le i) _
    have he := add_le_add (add_le_add (hb 0) (hb 1)) (hb 2)
    simp [Fin.sum_univ_succ, hd, h 0 1, h 0 2, h 1 2] at he
    apply (le_div_iff₀ (norm_pos_iff.mpr hn)).mpr
    apply le_of_sq_le_sq _ hm
    rw [mul_pow, hroot, complex_skew_three_op_norm_sq S hs]
    linarith
  refine ⟨?_, ?_⟩
  · let W : Matrix (Fin 3) (Fin 3) ℂ := !![0,1,1;-1,0,1;-1,-1,0]
    have hn : W ≠ 0 := by
      intro h
      have hh := congrArg (fun M => M 0 1) h
      norm_num [W] at hh
    have hs : Wᵀ = -W := by ext i j : 1; fin_cases i <;> fin_cases j <;> norm_num [W]
    have hw : ‖W‖ ^ 2 = 3 := by
      rw [complex_skew_three_op_norm_sq W hs]
      change Complex.normSq 1 + Complex.normSq 1 + Complex.normSq 1 = 3
      norm_num
    have hr (i : Fin 3) : ‖matrix_coordinate_cut W {i}‖ ^ 2 = 2 := by
      rw [matrix_coordinate_cut_singleton_sq W i (by fin_cases i <;> simp [W])]
      fin_cases i <;> norm_num [W, Fin.sum_univ_succ]
    refine ⟨W, hn, hs, le_antisymm (lower W hn hs) ?_⟩
    unfold matrix_coordinate_cut_ratio
    apply (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr
    apply Finset.sup'_le
    intro A _
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hroot, hw, show (2 : ℝ) / 3 * 3 = 2 by norm_num]
    have allcuts : ∀ B : Finset (Fin 3), B = ∅ ∨ B = Finset.univ ∨
        ∃ i : Fin 3, B = {i} ∨ B = ({i} : Finset (Fin 3))ᶜ := by decide
    rcases allcuts A with rfl | rfl | ⟨i, rfl | rfl⟩
    · have he : matrix_coordinate_cut W ∅ = 0 := by ext; simp [matrix_coordinate_cut]
      norm_num [he]
    · have he : matrix_coordinate_cut W Finset.univ = 0 := by ext; simp [matrix_coordinate_cut]
      norm_num [he]
    · exact (hr i).le
    · have he : matrix_coordinate_cut W ({i} : Finset (Fin 3))ᶜ =
          -(matrix_coordinate_cut W {i})ᴴ := by
        have hs' : Wᴴ = -W := by ext a b : 1; fin_cases a <;> fin_cases b <;> norm_num [W]
        ext j k : 1
        have h : star (W k j) = -W j k := congrArg (fun M => M j k) hs'
        simp only [matrix_coordinate_cut, Matrix.of_apply, Finset.mem_compl, not_not, Matrix.neg_apply, Matrix.conjTranspose_apply, and_comm]
        split <;> simp only [h, neg_neg, star_zero, neg_zero]
      rw [he, norm_neg, Matrix.l2_opNorm_conjTranspose, hr]
  · rintro _ ⟨S, hn, hs, rfl⟩
    exact lower S hn hs

theorem qubit_pair_measurement_three_ratio :
    ∃ (p : Fin 3 → Fin 3 → ℝ) (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ i j, p i j ∈ Set.Icc (0:ℝ) 1) ∧ E = (fun i => Matrix.diagonal fun j => (p i j : ℂ)) ∧
      is_povm 3 E ∧ 0 < qubit_measurement_coherence E false ∧
      qubit_measurement_coherence E true / qubit_measurement_coherence E false =
        Real.sqrt (2 / 3) := by
  let p := fun i j : Fin 3 => if j = i then (0 : ℝ) else 1 / 2
  let E := fun i => Matrix.diagonal fun j => (p i j : ℂ)
  have hp : is_povm 3 E := by
    constructor
    · intro i
      apply Matrix.PosSemidef.diagonal
      intro j
      change 0 ≤ (p i j : ℂ)
      simp only [p, Complex.zero_le_real]
      split <;> norm_num
    · ext i j : 1
      fin_cases i <;> fin_cases j <;>
        simp +decide [E, p, Fin.sum_univ_succ, Matrix.diagonal_apply, Matrix.one_apply] <;> norm_num
  let d := fun (Q : Matrix (Fin 3) (Fin 2) ℂ) (i : Fin 3) => (Qᴴ * E i * Q).det.re
  let m := fun (Q : Matrix (Fin 3) (Fin 2) ℂ) (i j : Fin 3) =>
    Q i 0 * Q j 1 - Q i 1 * Q j 0
  have hform (Q : Matrix (Fin 3) (Fin 2) ℂ) :
      d Q 0 = Complex.normSq (m Q 1 2) / 4 ∧
      d Q 1 = Complex.normSq (m Q 0 2) / 4 ∧
      d Q 2 = Complex.normSq (m Q 0 1) / 4 := by
    have h (i : Fin 3) : 2 * d Q i = ∑ j, ∑ k, p i j * p i k * Complex.normSq (m Q j k) :=
      qubit_diagonal_compression_determinant (p i) Q
    have ha (i j : Fin 3) : Complex.normSq (m Q j i) = Complex.normSq (m Q i j) := by
      rw [show m Q j i = -m Q i j by unfold m; ring, Complex.normSq_neg]
    have hz (i : Fin 3) : m Q i i = 0 := by unfold m; ring
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp +decide [Fin.sum_univ_three, p, ha 0 1, ha 0 2, ha 1 2, hz] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  have hsum (Q : Matrix (Fin 3) (Fin 2) ℂ) (hQ : Q.Isometry) :
      Real.sqrt (d Q 0) ^ 2 + Real.sqrt (d Q 1) ^ 2 + Real.sqrt (d Q 2) ^ 2 = 1 / 4 := by
    have h := qubit_diagonal_compression_determinant (fun _ : Fin 3 => 1) Q
    change Qᴴ * Q = 1 at hQ
    have ha (i j : Fin 3) : Complex.normSq (m Q j i) = Complex.normSq (m Q i j) := by
      rw [show m Q j i = -m Q i j by unfold m; ring, Complex.normSq_neg]
    have hz (i : Fin 3) : m Q i i = 0 := by unfold m; ring
    change 2 * _ = ∑ j, ∑ k, (1 : ℝ) * 1 * Complex.normSq (m Q j k) at h
    norm_num [Matrix.diagonal_one, hQ, Fin.sum_univ_succ, ha 0 1, ha 0 2, ha 1 2, hz] at h
    obtain ⟨h0,h1,h2⟩ := hform Q
    have hn (z : ℂ) : 0 ≤ Complex.normSq z / 4 := by
      exact div_nonneg (Complex.normSq_nonneg _) (by norm_num)
    rw [h0, h1, h2, Real.sq_sqrt (hn _), Real.sq_sqrt (hn _), Real.sq_sqrt (hn _)]
    linarith
  have hoff (Q : Matrix (Fin 3) (Fin 2) ℂ) (hQ : Q.Isometry) (i : Fin 3) :
      (Qᴴ * E i * Q) 0 1 = -(star (Q i 0) * Q i 1) / 2 := by
    have ho : (Qᴴ * Q) 0 1 = 0 := by rw [show Qᴴ * Q = 1 from hQ]; simp
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, Complex.star_def] at ho
    fin_cases i <;>
      simp +decide [E, p, Matrix.mul_apply (N := Q), Matrix.mul_diagonal,
        Matrix.conjTranspose_apply, Fin.sum_univ_three, Complex.star_def] <;> linear_combination ho / 2
  have hdis (Q : Matrix (Fin 3) (Fin 2) ℂ) (hQ : Q.Isometry)
      (hc : ∀ i, (Qᴴ * E i * Q) 0 1 = 0) :
      d Q 0 = 0 ∨ d Q 1 = 0 ∨ d Q 2 = 0 := by
    have hd (i : Fin 3) : Q i 0 = 0 ∨ Q i 1 = 0 := by
      have hh := hc i
      rw [hoff Q hQ] at hh
      simpa using hh
    obtain ⟨h0,h1,h2⟩ := hform Q
    rw [h0,h1,h2]
    rcases hd 0 with h | h <;> rcases hd 1 with g | g <;> rcases hd 2 with k | k <;>
      simp [m,h,g,k]
  have hf : qubit_measurement_coherence E false = Real.sqrt (3 / 4) := by
    unfold qubit_measurement_coherence
    apply IsGreatest.csSup_eq
    constructor
    · let a : ℝ := Real.sqrt (1 / 2)
      let b : ℝ := Real.sqrt (1 / 6)
      have ha : a ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have hb : b ^ 2 = 1 / 6 := Real.sq_sqrt (by norm_num)
      have ha' : (a : ℂ) ^ 2 = 1 / 2 := by simpa using congrArg Complex.ofReal ha
      have hb' : (b : ℂ) ^ 2 = 1 / 6 := by simpa using congrArg Complex.ofReal hb
      let R : Matrix (Fin 3) (Fin 2) ℂ := !![↑a,↑b;-↑a,↑b;0,-2*↑b]
      have hr : R.Isometry := by
        unfold Matrix.Isometry
        ext i j : 1
        fin_cases i <;> fin_cases j <;>
          simp [R, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
          ring_nf <;> norm_num [ha', hb', map_ofNat]
      refine ⟨R, hr, by simp, ?_⟩
      have hx : Complex.normSq (a : ℂ) = 1 / 2 := by simpa only [Complex.normSq_ofReal, ← sq] using ha
      have hy : Complex.normSq (b : ℂ) = 1 / 6 := by simpa only [Complex.normSq_ofReal, ← sq] using hb
      obtain ⟨h0,h1,h2⟩ := hform R
      have hz : m R 0 1 = 2 * (a : ℂ) * b := by simp [m, R]; ring
      norm_num [hz, show m R 1 2 = 2 * (a : ℂ) * b by simp [m, R]; ring,
        show m R 0 2 = -(2 * (a : ℂ) * b) by simp [m, R]; ring,
        map_mul, hx, hy, Complex.normSq_ofNat] at h0 h1 h2
      change _ = ∑ i, Real.sqrt (d R i)
      simp only [Fin.sum_univ_three, h0, h1, h2]
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [Real.sq_sqrt (by norm_num)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 12 by norm_num)]
    · rintro _ ⟨Q,hQ,_,rfl⟩
      change (∑ i, Real.sqrt (d Q i)) ≤ _
      rw [Fin.sum_univ_three]
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by norm_num)]
      nlinarith [hsum Q hQ, sq_nonneg (Real.sqrt (d Q 0) - Real.sqrt (d Q 1)),
        sq_nonneg (Real.sqrt (d Q 0) - Real.sqrt (d Q 2)),
        sq_nonneg (Real.sqrt (d Q 1) - Real.sqrt (d Q 2))]
  have hz : qubit_measurement_coherence E true = Real.sqrt (1 / 2) := by
    unfold qubit_measurement_coherence
    apply IsGreatest.csSup_eq
    constructor
    · let a : ℝ := Real.sqrt (1 / 2)
      have ha : a ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      have ha' : (a : ℂ) ^ 2 = 1 / 2 := by simpa using congrArg Complex.ofReal ha
      let R : Matrix (Fin 3) (Fin 2) ℂ := !![1,0;0,↑a;0,↑a]
      have hr : R.Isometry := by
        unfold Matrix.Isometry
        ext i j : 1
        fin_cases i <;> fin_cases j <;>
          simp [R, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;>
          ring_nf <;> norm_num [ha']
      refine ⟨R, hr, ?_, ?_⟩
      · intro _ i
        rw [hoff R hr]
        fin_cases i <;> simp [R]
      have hx : Complex.normSq (a : ℂ) = 1 / 2 := by simpa only [Complex.normSq_ofReal, ← sq] using ha
      obtain ⟨h0,h1,h2⟩ := hform R
      norm_num [show m R 0 1 = ↑a by simp [m,R], show m R 0 2 = ↑a by simp [m,R],
        show m R 1 2 = 0 by simp [m,R], hx] at h0 h1 h2
      change _ = ∑ i, Real.sqrt (d R i)
      simp only [Fin.sum_univ_three, h0, h1, h2, Real.sqrt_zero, zero_add]
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      rw [Real.sq_sqrt (by norm_num)]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
    · rintro _ ⟨Q,hQ,he,rfl⟩
      change (∑ i, Real.sqrt (d Q i)) ≤ _
      rw [Fin.sum_univ_three]
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by norm_num)]
      have h := hsum Q hQ
      rcases hdis Q hQ (he rfl) with g | g | g <;>
        simp only [g, Real.sqrt_zero] at h ⊢
      · nlinarith [sq_nonneg (Real.sqrt (d Q 1) - Real.sqrt (d Q 2))]
      · nlinarith [sq_nonneg (Real.sqrt (d Q 0) - Real.sqrt (d Q 2))]
      · nlinarith [sq_nonneg (Real.sqrt (d Q 0) - Real.sqrt (d Q 1))]
  have hi (i j : Fin 3) : p i j ∈ Set.Icc (0:ℝ) 1 := by
    simp only [p, Set.mem_Icc]
    split <;> norm_num
  refine ⟨p,E,hi,rfl,hp,by rw [hf]; positivity,?_⟩
  rw [hf, hz, ← Real.sqrt_div (by norm_num)]
  norm_num

theorem qubit_diagonal_three_matches_skew_minimum :
    IsLeast {r : ℝ | ∃ S : Matrix (Fin 3) (Fin 3) ℂ,
      S ≠ 0 ∧ S.transpose = -S ∧ r = matrix_coordinate_cut_ratio S} (Real.sqrt (2 / 3)) ∧
    IsLeast {r : ℝ | ∃ (p : Fin 3 → Fin 3 → ℝ) (E : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ),
      (∀ i j, p i j ∈ Set.Icc (0:ℝ) 1) ∧ E = (fun i => Matrix.diagonal fun j => (p i j : ℂ)) ∧
      is_povm 3 E ∧ 0 < qubit_measurement_coherence E false ∧
      r = qubit_measurement_coherence E true / qubit_measurement_coherence E false}
      (Real.sqrt (2 / 3)) := by
  refine ⟨skew_three_coordinate_cut_minimum, ?_, ?_⟩
  · obtain ⟨p,E,hp,he,hm,hf,hr⟩ := qubit_pair_measurement_three_ratio
    exact ⟨p,E,hp,he,hm,hf,hr.symm⟩
  · rintro _ ⟨p,E,hp,rfl,_,hf,rfl⟩
    apply (le_div_iff₀ hf).mpr
    exact qubit_diagonal_readout_of_cut_bound (Real.sqrt_nonneg _)
      (fun S hn hs => skew_three_coordinate_cut_minimum.2 ⟨S, hn, hs, rfl⟩) p hp
