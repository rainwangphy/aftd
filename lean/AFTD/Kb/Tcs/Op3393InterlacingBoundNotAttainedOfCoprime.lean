import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphAlgebraicConnectivity
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation

/-!
# op3393_interlacing_bound_not_attained_of_coprime

Topic: combinatorics   Node: 944a2f7d132e

Provenance: original. Related work: Partial result for OP-3393 (a question raised here on arXiv:2612.13631, Proposition 7.2, which shows that three equally spaced diameters attain the Weyl interlacing bound for p = 3, n = 6m; the paper proves nothing for p >= 4). Found in IN-1805, 2026-12-10; consistent with the exhaustive census of experiment 57676.

Let p >= 4, k = floor(p/2) + 1, n > 2k, and let F be a set of p edges of the complement of the cycle graph C_n. Adding p edges raises the algebraic connectivity of C_n to at most the Weyl interlacing bound 4 sin^2(pi k / n) (the (p+2)-nd Laplacian eigenvalue of C_n). If n is coprime to k, the bound is not attained: the algebraic connectivity of C_n with the edges of F added is strictly less than 4 sin^2(pi k / n).
-/

open Matrix in
lemma op3393_cf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (c : ℝ)
    (hx1 : ∑ v, x v = 0)
    (hq : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) < c * (x ⬝ᵥ x)) :
    simple_graph_algebraic_connectivity G < c := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hq
  have hpsd := G.posSemidef_lapMatrix ℝ
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hx0
    simp only [dotProduct]
    exact lt_of_lt_of_le (mul_self_pos.mpr hv)
      (Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ v))
  have hq0 : 0 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
    have := hpsd.dotProduct_mulVec_nonneg x
    simpa using this
  have hc : 0 < c := by nlinarith
  unfold simple_graph_algebraic_connectivity
  split_ifs with h2
  swap
  · exact hc
  by_contra hcon
  rw [not_lt] at hcon
  set hA := G.isHermitian_lapMatrix ℝ with hAdef
  set U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ) with hU
  have hUU' : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [star_eq_conjTranspose] using this
  have hspec : G.lapMatrix ℝ = U * diagonal hA.eigenvalues * Uᵀ := by
    have := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose] using this
  have hdot : ∀ a b : V → ℝ, a ⬝ᵥ b = (Uᵀ *ᵥ a) ⬝ᵥ (Uᵀ *ᵥ b) := by
    intro a b
    rw [mulVec_transpose, mulVec_transpose, ← dotProduct_mulVec, ← mulVec_transpose,
      mulVec_mulVec, hUU', one_mulVec]
  have hquad : ∀ a b : V → ℝ, a ⬝ᵥ (G.lapMatrix ℝ *ᵥ b) =
      ∑ i, hA.eigenvalues i * ((Uᵀ *ᵥ a) i * (Uᵀ *ᵥ b) i) := by
    intro a b
    conv_lhs => rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose]
    simp only [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  set y := Uᵀ *ᵥ x with hy
  set z := Uᵀ *ᵥ (fun _ : V => (1 : ℝ)) with hz
  set i0 : V := (Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨Fintype.card V - 1, by omega⟩
    with hi0
  have hlam : ∀ i, i ≠ i0 → c ≤ hA.eigenvalues i := by
    intro i hi
    refine le_trans hcon ?_
    unfold Matrix.IsHermitian.eigenvalues
    apply hA.eigenvalues₀_antitone
    have hne : (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i ≠
        ⟨Fintype.card V - 1, by omega⟩ := by
      intro h
      apply hi
      rw [hi0, ← h, Equiv.apply_symm_apply]
    have hlt := ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm i).isLt
    rw [Fin.le_def]
    have : ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm i).val ≠
        Fintype.card V - 1 := fun h => hne (Fin.ext h)
    simp only
    omega
  have hlam0 : ∀ i, 0 ≤ hA.eigenvalues i := fun i => hpsd.eigenvalues_nonneg i
  -- z vanishes off i0
  have hone : (fun _ : V => (1 : ℝ)) ⬝ᵥ (G.lapMatrix ℝ *ᵥ (fun _ : V => (1 : ℝ))) = 0 := by
    rw [SimpleGraph.lapMatrix_mulVec_const_eq_zero]; simp
  rw [hquad] at hone
  have hz0 : ∀ i, i ≠ i0 → z i = 0 := by
    intro i hi
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ hA.eigenvalues j * (z j * z j) :=
      fun j _ => mul_nonneg (hlam0 j) (mul_self_nonneg _)
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hone i (Finset.mem_univ i)
    have hpos : 0 < hA.eigenvalues i := lt_of_lt_of_le hc (hlam i hi)
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact mul_self_eq_zero.mp h
  have hzz : (fun _ : V => (1 : ℝ)) ⬝ᵥ (fun _ : V => (1 : ℝ)) = z i0 * z i0 := by
    rw [hdot]
    simp only [dotProduct]
    rw [Finset.sum_eq_single i0]
    · intro i _ hi; change z i * z i = 0; rw [hz0 i hi]; ring
    · simp
  have hcard : (fun _ : V => (1 : ℝ)) ⬝ᵥ (fun _ : V => (1 : ℝ)) = Fintype.card V := by
    simp [dotProduct]
  have hzi0 : z i0 ≠ 0 := by
    intro h
    rw [hcard, h] at hzz
    have : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
    linarith
  have hyz : y i0 * z i0 = 0 := by
    have h1 : x ⬝ᵥ (fun _ : V => (1 : ℝ)) = 0 := by simpa [dotProduct] using hx1
    rw [hdot] at h1
    simp only [dotProduct] at h1
    rw [Finset.sum_eq_single i0] at h1
    · exact h1
    · intro i _ hi; change y i * z i = 0; rw [hz0 i hi]; ring
    · simp
  have hy0 : y i0 = 0 := by
    rcases mul_eq_zero.mp hyz with h | h
    · exact h
    · exact absurd h hzi0
  rw [hquad, hdot x x] at hq
  simp only [dotProduct] at hq
  rw [Finset.mul_sum] at hq
  have : ∑ i, c * (y i * y i) ≤ ∑ i, hA.eigenvalues i * (y i * y i) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i = i0
    · rw [hi, hy0]; simp
    · exact mul_le_mul_of_nonneg_right (hlam i hi) (mul_self_nonneg _)
  linarith


open Matrix in
lemma op3393_orth {V : Type*} [Fintype V] (A : Matrix V V ℝ) (hA : A.IsSymm) (k : ℕ)
    (y : Fin k → V → ℝ) (θ : Fin k → ℝ) (hθ : Function.Injective θ)
    (hy : ∀ i, A *ᵥ y i = θ i • y i) :
    (∑ i, y i) ⬝ᵥ (A *ᵥ ∑ i, y i) = ∑ i, θ i * (y i ⬝ᵥ y i) ∧
    (∑ i, y i) ⬝ᵥ (∑ i, y i) = ∑ i, y i ⬝ᵥ y i := by
  have horth : ∀ i j, i ≠ j → y i ⬝ᵥ y j = 0 := by
    intro i j hij
    have h1 : y i ⬝ᵥ (A *ᵥ y j) = (A *ᵥ y i) ⬝ᵥ y j := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]
    rw [hy, hy, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
    have h2 : (θ j - θ i) * (y i ⬝ᵥ y j) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd (hθ (sub_eq_zero.mp h)).symm hij
    · exact h
  constructor
  · rw [mulVec_sum, sum_dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [dotProduct_sum, Finset.sum_eq_single i]
    · rw [hy, dotProduct_smul, smul_eq_mul]
    · intro j _ hji
      rw [hy, dotProduct_smul, horth i j (Ne.symm hji)]; simp
    · simp
  · rw [sum_dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [dotProduct_sum, Finset.sum_eq_single i]
    · intro j _ hji
      exact horth i j (Ne.symm hji)
    · simp

open Matrix in
lemma op3393_quad_sup {V : Type*} [Fintype V] [DecidableEq V] (C H : SimpleGraph V)
    [DecidableRel C.Adj] [DecidableRel (C ⊔ H).Adj] (x : V → ℝ)
    (hx : ∀ u v, H.Adj u v → x u = x v) :
    x ⬝ᵥ ((C ⊔ H).lapMatrix ℝ *ᵥ x) = x ⬝ᵥ (C.lapMatrix ℝ *ᵥ x) := by
  rw [← toLinearMap₂'_apply', ← toLinearMap₂'_apply', SimpleGraph.lapMatrix_toLinearMap₂',
    SimpleGraph.lapMatrix_toLinearMap₂']
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hC : C.Adj i j
  · have : (C ⊔ H).Adj i j := Or.inl hC
    rw [if_pos this, if_pos hC]
  · rw [if_neg hC]
    by_cases hH : H.Adj i j
    · rw [hx i j hH]; simp
    · have : ¬ (C ⊔ H).Adj i j := by
        rw [SimpleGraph.sup_adj]; tauto
      rw [if_neg this]

lemma op3393_theta_lt (n j j' : ℕ) (h : j < j') (h2 : 2 * j' < n) :
    4 * Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) ^ 2 <
      4 * Real.sin (Real.pi * (j' : ℝ) / (n : ℝ)) ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hjj : (j : ℝ) < j' := by exact_mod_cast h
  have h2' : (2 : ℝ) * j' < n := by exact_mod_cast h2
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hpi := Real.pi_pos
  have h0 : 0 ≤ Real.pi * (j : ℝ) / (n : ℝ) := by positivity
  have hlt : Real.pi * (j : ℝ) / (n : ℝ) < Real.pi * (j' : ℝ) / (n : ℝ) := by
    apply div_lt_div_of_pos_right _ hn
    exact mul_lt_mul_of_pos_left hjj hpi
  have hle : Real.pi * (j' : ℝ) / (n : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hn (by norm_num)]
    nlinarith
  have hs0 : 0 ≤ Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hs : Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) < Real.sin (Real.pi * (j' : ℝ) / (n : ℝ)) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hle hlt
  nlinarith

/-- A single trigonometric mode on the cycle. -/
noncomputable def op3393_mode (n j : ℕ) (α β : ℝ) (u : Fin n) : ℝ :=
  α * Real.cos (2 * Real.pi * (j : ℝ) * ((u : ℕ) : ℝ) / (n : ℝ)) +
    β * Real.sin (2 * Real.pi * (j : ℝ) * ((u : ℕ) : ℝ) / (n : ℝ))

open Matrix in
lemma op3393_mode_eig (n j : ℕ) [DecidableRel (SimpleGraph.cycleGraph n).Adj]
    (hn : 3 ≤ n) (α β : ℝ) :
    (SimpleGraph.cycleGraph n).lapMatrix ℝ *ᵥ op3393_mode n j α β =
      (4 * Real.sin (Real.pi * (j : ℝ) / (n : ℝ)) ^ 2) • op3393_mode n j α β := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  set N : ℝ := ((m + 3 : ℕ) : ℝ) with hN
  have hNpos : 0 < N := by rw [hN]; positivity
  set gf : ℝ → ℝ := fun t => α * Real.cos (2 * Real.pi * (j : ℝ) * t / N) +
    β * Real.sin (2 * Real.pi * (j : ℝ) * t / N) with hgf
  have hper : ∀ t : ℝ, gf (t + N) = gf t := by
    intro t
    have e : 2 * Real.pi * (j : ℝ) * (t + N) / N =
        2 * Real.pi * (j : ℝ) * t / N + (j : ℝ) * (2 * Real.pi) := by
      field_simp
    simp only [hgf]
    rw [e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hrec : ∀ t : ℝ, gf (t + 1) + gf (t - 1) =
      2 * Real.cos (2 * Real.pi * (j : ℝ) / N) * gf t := by
    intro t
    have e1 : 2 * Real.pi * (j : ℝ) * (t + 1) / N =
        2 * Real.pi * (j : ℝ) * t / N + 2 * Real.pi * (j : ℝ) / N := by ring
    have e2 : 2 * Real.pi * (j : ℝ) * (t - 1) / N =
        2 * Real.pi * (j : ℝ) * t / N - 2 * Real.pi * (j : ℝ) / N := by ring
    simp only [hgf]
    rw [e1, e2, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    ring
  have hmode : ∀ u : Fin (m + 3), op3393_mode (m + 3) j α β u = gf ((u : ℕ) : ℝ) := fun u => rfl
  have hplus : ∀ u : Fin (m + 3), gf (((u + 1 : Fin (m + 3)) : ℕ) : ℝ) = gf (((u : ℕ) : ℝ) + 1) := by
    intro u
    have hv : ((u + 1 : Fin (m + 3)) : ℕ) = ((u : ℕ) + 1) % (m + 3) := by
      rw [Fin.val_add]; rfl
    by_cases hlt : (u : ℕ) + 1 < m + 3
    · rw [hv, Nat.mod_eq_of_lt hlt]; push_cast; rfl
    · have hu : (u : ℕ) + 1 = m + 3 := by have := u.isLt; omega
      rw [hv, hu, Nat.mod_self]
      have : ((u : ℕ) : ℝ) + 1 = (0 : ℝ) + N := by
        have hc := congrArg (Nat.cast : ℕ → ℝ) hu
        rw [hN]; push_cast at hc ⊢; linarith
      rw [this, hper]; simp
  have hminus : ∀ u : Fin (m + 3), gf (((u - 1 : Fin (m + 3)) : ℕ) : ℝ) = gf (((u : ℕ) : ℝ) - 1) := by
    intro u
    have hv : ((u - 1 : Fin (m + 3)) : ℕ) = ((m + 3 - 1) + (u : ℕ)) % (m + 3) := by
      rw [Fin.val_sub]; rfl
    by_cases h0 : (u : ℕ) = 0
    · rw [hv, h0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      have : (((m + 3 - 1 : ℕ)) : ℝ) = ((0 : ℝ) - 1) + N := by
        rw [hN]; push_cast [Nat.cast_sub (by omega : 1 ≤ m + 3)]; ring
      rw [this, hper]; simp
    · have : (m + 3 - 1) + (u : ℕ) = ((u : ℕ) - 1) + (m + 3) := by omega
      rw [hv, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := u.isLt; omega)]
      rw [Nat.cast_sub (by omega)]; simp
  have hth : 4 * Real.sin (Real.pi * (j : ℝ) / N) ^ 2 =
      2 - 2 * Real.cos (2 * Real.pi * (j : ℝ) / N) := by
    have e : 2 * Real.pi * (j : ℝ) / N = 2 * (Real.pi * (j : ℝ) / N) := by ring
    rw [e, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (j : ℝ) / N)]
  funext u
  have hdeg : (SimpleGraph.cycleGraph (m + 3)).degree u = 2 := by
    convert SimpleGraph.cycleGraph_degree_three_le (v := u)
  have hnb : (SimpleGraph.cycleGraph (m + 3)).neighborFinset u = {u - 1, u + 1} := by
    convert SimpleGraph.cycleGraph_neighborFinset (v := u)
  rw [SimpleGraph.lapMatrix_mulVec_apply, hdeg, hnb, Finset.sum_pair]
  · simp only [Pi.smul_apply, smul_eq_mul, hmode]
    rw [hplus, hminus, hth]
    have := hrec ((u : ℕ) : ℝ)
    push_cast
    linarith
  · intro h
    have h1 := congrArg Fin.val h
    rw [Fin.val_sub, Fin.val_add] at h1
    have h1' : (m + 3 - 1 + (u : ℕ)) % (m + 3) = ((u : ℕ) + 1) % (m + 3) := h1
    have := u.isLt
    by_cases h0 : (u : ℕ) = 0
    · rw [h0] at h1'
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1'
      omega
    · have e : (m + 3 - 1) + (u : ℕ) = ((u : ℕ) - 1) + (m + 3) := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1'
      by_cases hlt : (u : ℕ) + 1 < m + 3
      · rw [Nat.mod_eq_of_lt hlt] at h1'; omega
      · have hu : (u : ℕ) + 1 = m + 3 := by omega
        rw [hu, Nat.mod_self] at h1'; omega


/-- The sum of the modes `1, ..., k` with coefficients `a`, `b`. -/
noncomputable def op3393_x (n k : ℕ) (a b : Fin k → ℝ) : Fin n → ℝ :=
  ∑ i : Fin k, op3393_mode n ((i : ℕ) + 1) (a i) (b i)

open Matrix in
lemma op3393_dot_pos {V : Type*} [Fintype V] (x : V → ℝ) (v : V) (hv : x v ≠ 0) :
    0 < x ⬝ᵥ x := by
  simp only [dotProduct]
  exact lt_of_lt_of_le (mul_self_pos.mpr hv)
    (Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ v))

open Matrix in
lemma op3393_case1 (n k : ℕ) (hn : 2 * k < n) (hk : 1 ≤ k)
    (F : Finset (Sym2 (Fin n))) (a b : Fin k → ℝ)
    (hconst : ∀ u v, s(u, v) ∈ F → op3393_x n k a b u = op3393_x n k a b v)
    (i0 : Fin k) (hi0 : (i0 : ℕ) + 1 < k) (hne : a i0 ≠ 0 ∨ b i0 ≠ 0) :
    simple_graph_algebraic_connectivity (SimpleGraph.cycleGraph n ⊔ SimpleGraph.fromEdgeSet F) <
      4 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 := by
  have hn3 : 3 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set C := SimpleGraph.cycleGraph n with hC
  set y : Fin k → Fin n → ℝ := fun i => op3393_mode n ((i : ℕ) + 1) (a i) (b i) with hy
  set θ : Fin k → ℝ :=
    fun i => 4 * Real.sin (Real.pi * ((((i : ℕ) + 1 : ℕ)) : ℝ) / (n : ℝ)) ^ 2 with hθ
  have hθinj : Function.Injective θ := by
    intro i j hij
    by_contra hne'
    have hij' : θ i = θ j := hij
    simp only [hθ] at hij'
    rcases lt_or_gt_of_ne (fun h => hne' (Fin.ext h)) with h | h
    · have := op3393_theta_lt n ((i : ℕ) + 1) ((j : ℕ) + 1) (by omega) (by have := j.isLt; omega)
      linarith
    · have := op3393_theta_lt n ((j : ℕ) + 1) ((i : ℕ) + 1) (by omega) (by have := i.isLt; omega)
      linarith
  have hθpos : ∀ i, 0 < θ i := by
    intro i
    have h := op3393_theta_lt n 0 ((i : ℕ) + 1) (by omega) (by have := i.isLt; omega)
    have e : 4 * Real.sin (Real.pi * ((0 : ℕ) : ℝ) / (n : ℝ)) ^ 2 = 0 := by simp
    rw [e] at h
    exact h
  have hθle : ∀ i, θ i ≤ 4 * Real.sin (Real.pi * (k : ℝ) / (n : ℝ)) ^ 2 := by
    intro i
    by_cases h : (i : ℕ) + 1 = k
    · simp only [hθ]; rw [h]
    · have := op3393_theta_lt n ((i : ℕ) + 1) k (by have := i.isLt; omega) hn
      exact this.le
  have heig : ∀ i, C.lapMatrix ℝ *ᵥ y i = θ i • y i :=
    fun i => op3393_mode_eig n ((i : ℕ) + 1) hn3 (a i) (b i)
  obtain ⟨hQ, hS⟩ := op3393_orth (C.lapMatrix ℝ) (C.isSymm_lapMatrix ℝ) k y θ hθinj heig
  have hx : op3393_x n k a b = ∑ i, y i := rfl
  have hnn : ∀ i, 0 ≤ y i ⬝ᵥ y i := fun i =>
    Finset.sum_nonneg fun v _ => mul_self_nonneg _
  have hy0 : 0 < y i0 ⬝ᵥ y i0 := by
    have h0 : y i0 ⟨0, by omega⟩ = a i0 := by
      simp [hy, op3393_mode]
    have h1 : y i0 ⟨1, by omega⟩ = a i0 * Real.cos (2 * Real.pi * (((i0 : ℕ) + 1 : ℕ) : ℝ) / n) +
        b i0 * Real.sin (2 * Real.pi * (((i0 : ℕ) + 1 : ℕ) : ℝ) / n) := by
      simp [hy, op3393_mode]
    by_cases ha : a i0 = 0
    · have hb : b i0 ≠ 0 := by tauto
      apply op3393_dot_pos (y i0) ⟨1, by omega⟩
      rw [h1, ha, zero_mul, zero_add]
      apply mul_ne_zero hb
      apply ne_of_gt
      apply Real.sin_pos_of_pos_of_lt_pi
      · positivity
      · rw [div_lt_iff₀ hnR]
        have : (2 : ℝ) * (((i0 : ℕ) + 1 : ℕ) : ℝ) < n := by
          exact_mod_cast (by omega : 2 * ((i0 : ℕ) + 1) < n)
        nlinarith [Real.pi_pos]
    · apply op3393_dot_pos (y i0) ⟨0, by omega⟩
      rw [h0]; exact ha
  apply op3393_cf _ (op3393_x n k a b)
  · have h1 : ∀ i, (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ y i = 0 := by
      intro i
      have e : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ (C.lapMatrix ℝ *ᵥ y i) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, (C.isSymm_lapMatrix ℝ).eq,
          SimpleGraph.lapMatrix_mulVec_const_eq_zero]
        simp
      rw [heig, dotProduct_smul, smul_eq_mul] at e
      rcases mul_eq_zero.mp e with h | h
      · exact absurd h (hθpos i).ne'
      · exact h
    have h2 : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ op3393_x n k a b = 0 := by
      rw [hx, dotProduct_sum]
      exact Finset.sum_eq_zero fun i _ => h1 i
    simpa [dotProduct] using h2
  · rw [op3393_quad_sup C (SimpleGraph.fromEdgeSet F) _
      (fun u v h => hconst u v (by rw [SimpleGraph.fromEdgeSet_adj] at h; exact h.1)),
      hx, hQ, hS, Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_mul_of_nonneg_right (hθle i) (hnn i)
    · refine ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_right ?_ hy0⟩
      exact op3393_theta_lt n ((i0 : ℕ) + 1) k hi0 hn

/-- The difference functional used for the dimension count. -/
noncomputable def op3393_D (n k : ℕ) (u v : Fin n) (c : Fin k ⊕ Fin k) : ℝ :=
  Sum.elim (fun i : Fin k => op3393_mode n ((i : ℕ) + 1) 1 0 u - op3393_mode n ((i : ℕ) + 1) 1 0 v)
    (fun i : Fin k => op3393_mode n ((i : ℕ) + 1) 0 1 u - op3393_mode n ((i : ℕ) + 1) 0 1 v) c

lemma op3393_diff (n k : ℕ) (w : Fin k ⊕ Fin k → ℝ) (u v : Fin n) :
    op3393_x n k (fun i => w (Sum.inl i)) (fun i => w (Sum.inr i)) u -
      op3393_x n k (fun i => w (Sum.inl i)) (fun i => w (Sum.inr i)) v =
      ∑ c, op3393_D n k u v c * w c := by
  rw [Fintype.sum_sum_type]
  simp only [op3393_x, Finset.sum_apply, op3393_D, Sum.elim_inl, Sum.elim_inr, op3393_mode]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem op3393_interlacing_bound_not_attained_of_coprime (p n : ℕ) (hp : 4 ≤ p)
    (hn : 2 * (p / 2 + 1) < n) (hcop : Nat.Coprime n (p / 2 + 1))
    (F : Finset (Sym2 (Fin n))) (hF : F.card = p)
    (hsub : (F : Set (Sym2 (Fin n))) ⊆ (SimpleGraph.cycleGraph n)ᶜ.edgeSet) :
    simple_graph_algebraic_connectivity (SimpleGraph.cycleGraph n ⊔ SimpleGraph.fromEdgeSet F) <
      4 * Real.sin (Real.pi * ((p / 2 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
  set k := p / 2 + 1 with hk
  have hk3 : 3 ≤ k := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  let M : Matrix F (Fin k ⊕ Fin k) ℝ :=
    fun e c => op3393_D n k (Quot.out e.1).1 (Quot.out e.1).2 c
  have hker : LinearMap.ker (Matrix.mulVecLin M) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_coe, Fintype.card_sum, Fintype.card_fin, hF]
    omega
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
  set a : Fin k → ℝ := fun i => w (Sum.inl i) with ha
  set b : Fin k → ℝ := fun i => w (Sum.inr i) with hb
  have hconst : ∀ u v, s(u, v) ∈ F → op3393_x n k a b u = op3393_x n k a b v := by
    intro u v huv
    have h := congrFun hw ⟨s(u, v), huv⟩
    have h' : ∑ c, op3393_D n k (Quot.out (s(u, v))).1 (Quot.out (s(u, v))).2 c * w c = 0 := h
    rw [← op3393_diff] at h'
    have hq : s((Quot.out (s(u, v))).1, (Quot.out (s(u, v))).2) = s(u, v) :=
      Quot.out_eq (s(u, v))
    rcases Sym2.eq_iff.mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at h'; linarith
    · rw [h1, h2] at h'; linarith
  by_cases hlow : ∃ i : Fin k, (i : ℕ) + 1 < k ∧ (a i ≠ 0 ∨ b i ≠ 0)
  · obtain ⟨i0, h1, h2⟩ := hlow
    exact op3393_case1 n k hn (by omega) F a b hconst i0 h1 h2
  · have hlow' : ∀ i : Fin k, (i : ℕ) + 1 < k → a i = 0 ∧ b i = 0 := by
      intro i hi
      by_contra hcon
      exact hlow ⟨i, hi, by tauto⟩
    set l : Fin k := ⟨k - 1, by omega⟩ with hl
    have hl1 : (l : ℕ) + 1 = k := by simp only [hl]; omega
    have hx : ∀ u, op3393_x n k a b u = op3393_mode n k (a l) (b l) u := by
      intro u
      simp only [op3393_x, Finset.sum_apply]
      rw [Finset.sum_eq_single l]
      · rw [hl1]
      · intro i _ hi
        have hi' : (i : ℕ) + 1 < k := by
          have := i.isLt
          have : (i : ℕ) ≠ k - 1 := fun h => hi (Fin.ext h)
          omega
        obtain ⟨h1, h2⟩ := hlow' i hi'
        simp [op3393_mode, h1, h2]
      · simp
    have hlne : ¬ (a l = 0 ∧ b l = 0) := by
      rintro ⟨h1, h2⟩
      apply hw0
      funext c
      rcases c with i | i
      · by_cases hi : i = l
        · rw [hi]; exact h1
        · have hi' : (i : ℕ) + 1 < k := by
            have := i.isLt
            have : (i : ℕ) ≠ k - 1 := fun h => hi (Fin.ext h)
            omega
          exact (hlow' i hi').1
      · by_cases hi : i = l
        · rw [hi]; exact h2
        · have hi' : (i : ℕ) + 1 < k := by
            have := i.isLt
            have : (i : ℕ) ≠ k - 1 := fun h => hi (Fin.ext h)
            omega
          exact (hlow' i hi').2
    set zc : ℂ := ⟨a l, b l⟩ with hzc
    set r : ℝ := ‖zc‖ with hr
    set φ : ℝ := Complex.arg zc with hφ
    have hr0 : r ≠ 0 := by
      rw [hr]
      apply norm_ne_zero_iff.mpr
      intro h
      apply hlne
      exact ⟨congrArg Complex.re h, congrArg Complex.im h⟩
    have hal : a l = r * Real.cos φ := (Complex.norm_mul_cos_arg zc).symm
    have hbl : b l = r * Real.sin φ := (Complex.norm_mul_sin_arg zc).symm
    have hxcos : ∀ u : Fin n, op3393_x n k a b u =
        r * Real.cos (2 * Real.pi * (k : ℝ) * ((u : ℕ) : ℝ) / (n : ℝ) - φ) := by
      intro u
      rw [hx, op3393_mode, hal, hbl, Real.cos_sub]; ring
    have hcop' : IsCoprime (n : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    obtain ⟨s', t', hst⟩ := id hcop'
    have hbez : (s' : ℝ) * n + t' * k = 1 := by exact_mod_cast hst
    set ψ : ℝ := (t' : ℝ) * φ with hψ
    have h0k : 0 < k := by omega
    set a' : Fin k → ℝ := Pi.single ⟨0, h0k⟩ (Real.cos ψ) with ha'
    set b' : Fin k → ℝ := Pi.single ⟨0, h0k⟩ (Real.sin ψ) with hb'
    have hx' : ∀ u : Fin n, op3393_x n k a' b' u =
        Real.cos (2 * Real.pi * ((u : ℕ) : ℝ) / (n : ℝ) - ψ) := by
      intro u
      simp only [op3393_x, Finset.sum_apply]
      rw [Finset.sum_eq_single ⟨0, h0k⟩]
      · simp only [op3393_mode, ha', hb', Pi.single_eq_same, Real.cos_sub]
        push_cast
        ring_nf
      · intro i _ hi
        simp only [op3393_mode, ha', hb']
        rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]
        ring
      · simp
    have hne' : a' ⟨0, h0k⟩ ≠ 0 ∨ b' ⟨0, h0k⟩ ≠ 0 := by
      simp only [ha', hb', Pi.single_eq_same]
      by_contra hcon
      have h1 : Real.cos ψ = 0 := by tauto
      have h2 : Real.sin ψ = 0 := by tauto
      have := Real.sin_sq_add_cos_sq ψ
      rw [h1, h2] at this
      norm_num at this
    apply op3393_case1 n k hn (by omega) F a' b' _ ⟨0, h0k⟩ (by simp only; omega) hne'
    intro u v huv
    rw [hx', hx']
    have huv_ne : u ≠ v := by
      have h := hsub (Finset.mem_coe.mpr huv)
      rw [SimpleGraph.mem_edgeSet] at h
      exact h.ne
    have hc := hconst u v huv
    rw [hxcos, hxcos] at hc
    have hc' := mul_left_cancel₀ hr0 hc
    obtain ⟨m, hm | hm⟩ := Real.cos_eq_cos_iff.mp hc'
    · exfalso
      have e3 : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hnR
      have e : (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * (k : ℝ) = m * n := by
        have h2 : 2 * Real.pi * ((((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * (k : ℝ) - m * n) = 0 := by
          linear_combination (n : ℝ) * hm + (2 * Real.pi * k * u - 2 * Real.pi * k * v) * e3
        rcases mul_eq_zero.mp h2 with h | h
        · exact absurd h (by positivity)
        · linarith
      have eZ : (((v : ℕ) : ℤ) - ((u : ℕ) : ℤ)) * (k : ℤ) = m * n := by exact_mod_cast e
      have hdvd : (n : ℤ) ∣ (((v : ℕ) : ℤ) - ((u : ℕ) : ℤ)) :=
        hcop'.dvd_of_dvd_mul_right ⟨m, by rw [eZ]; ring⟩
      have habs : |(((v : ℕ) : ℤ) - ((u : ℕ) : ℤ))| < (n : ℤ) := by
        have h1 := u.isLt
        have h2 := v.isLt
        rw [abs_lt]; constructor <;> omega
      have hz := Int.eq_zero_of_abs_lt_dvd hdvd habs
      apply huv_ne
      apply Fin.ext
      omega
    · apply Real.cos_eq_cos_iff.mpr
      refine ⟨s' * (((u : ℕ) : ℤ) + ((v : ℕ) : ℤ)) + t' * m, Or.inr ?_⟩
      have e3 : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hnR
      push_cast
      rw [hψ]
      linear_combination (t' : ℝ) * hm -
        2 * Real.pi * (((u : ℕ) : ℝ) + ((v : ℕ) : ℝ)) * (n : ℝ)⁻¹ * hbez +
        2 * Real.pi * (((u : ℕ) : ℝ) + ((v : ℕ) : ℝ)) * (s' : ℝ) * e3
