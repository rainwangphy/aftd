import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphAlgebraicConnectivity
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.Op3393InterlacingBoundNotAttainedOfCoprime
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.C

/-!
# op3393_interlacing_bound_not_attained_of_even_not_dvd

Topic: combinatorics   Node: 698793b923d8

Provenance: original. Related work: Partial result for OP-3393 (a question raised here on arXiv:2612.13631, Proposition 7.2, which shows that three equally spaced diameters attain the Weyl interlacing bound for p = 3, n = 6m; the paper proves nothing for p >= 4). Found in IN-1805, 2026-12-10; consistent with the exhaustive census of experiment 57676.

Let p >= 4, k = floor(p/2) + 1, n > 2k, and let F be a set of p edges of the complement of the cycle graph C_n. Adding p edges raises the algebraic connectivity of C_n to at most the Weyl interlacing bound 4 sin^2(pi k / n) (the (p+2)-nd Laplacian eigenvalue of C_n). If p is even and k does not divide n, the bound is not attained: the algebraic connectivity of C_n with the edges of F added is strictly less than 4 sin^2(pi k / n).
-/

/-- With one spare dimension, a nonzero coefficient vector constant on every added edge can be
chosen with a prescribed coordinate equal to zero. -/
lemma op3393_kernel_with_zero (n k p : ℕ) (F : Finset (Sym2 (Fin n))) (hF : F.card = p)
    (hpk : p + 1 < 2 * k) (c0 : Fin k ⊕ Fin k) :
    ∃ w : Fin k ⊕ Fin k → ℝ, w ≠ 0 ∧ w c0 = 0 ∧
      ∀ u v, s(u, v) ∈ F →
        op3393_x n k (fun i => w (Sum.inl i)) (fun i => w (Sum.inr i)) u =
          op3393_x n k (fun i => w (Sum.inl i)) (fun i => w (Sum.inr i)) v := by
  classical
  let M : Matrix (Option F) (Fin k ⊕ Fin k) ℝ :=
    fun e c => match e with
      | none => if c = c0 then 1 else 0
      | some e' => op3393_D n k (Quot.out e'.1).1 (Quot.out e'.1).2 c
  have hker : LinearMap.ker (Matrix.mulVecLin M) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    simp only [Fintype.card_option, Fintype.card_coe, Fintype.card_sum, Fintype.card_fin, hF]
    omega
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
  refine ⟨w, hw0, ?_, ?_⟩
  · have h := congrFun hw none
    have h' : ∑ c, (if c = c0 then (1 : ℝ) else 0) * w c = 0 := h
    simpa using h'
  · intro u v huv
    have h := congrFun hw (some ⟨s(u, v), huv⟩)
    have h' : ∑ c, op3393_D n k (Quot.out (s(u, v))).1 (Quot.out (s(u, v))).2 c * w c = 0 := h
    rw [← op3393_diff] at h'
    have hq : s((Quot.out (s(u, v))).1, (Quot.out (s(u, v))).2) = s(u, v) :=
      Quot.out_eq (s(u, v))
    rcases Sym2.eq_iff.mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at h'; linarith
    · rw [h1, h2] at h'; linarith

lemma op3393_pure (n k : ℕ) (hk : 1 ≤ k) (w : Fin k ⊕ Fin k → ℝ)
    (hlow : ∀ i : Fin k, (i : ℕ) + 1 < k → w (Sum.inl i) = 0 ∧ w (Sum.inr i) = 0) (u : Fin n) :
    op3393_x n k (fun i => w (Sum.inl i)) (fun i => w (Sum.inr i)) u =
      op3393_mode n k (w (Sum.inl ⟨k - 1, by omega⟩)) (w (Sum.inr ⟨k - 1, by omega⟩)) u := by
  have hl1 : ((⟨k - 1, by omega⟩ : Fin k) : ℕ) + 1 = k := by simp only; omega
  simp only [op3393_x, Finset.sum_apply]
  rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin k)]
  · rw [hl1]
  · intro i _ hi
    have hi' : (i : ℕ) + 1 < k := by
      have := i.isLt
      have : (i : ℕ) ≠ k - 1 := fun h => hi (Fin.ext h)
      omega
    obtain ⟨h1, h2⟩ := hlow i hi'
    simp [op3393_mode, h1, h2]
  · simp

theorem op3393_interlacing_bound_not_attained_of_even_not_dvd (p n : ℕ) (hp : 4 ≤ p) (hev : Even p)
    (hn : 2 * (p / 2 + 1) < n) (hnd : ¬ (p / 2 + 1) ∣ n)
    (F : Finset (Sym2 (Fin n))) (hF : F.card = p)
    (hsub : (F : Set (Sym2 (Fin n))) ⊆ (SimpleGraph.cycleGraph n)ᶜ.edgeSet) :
    simple_graph_algebraic_connectivity (SimpleGraph.cycleGraph n ⊔ SimpleGraph.fromEdgeSet F) <
      4 * Real.sin (Real.pi * ((p / 2 + 1 : ℕ) : ℝ) / (n : ℝ)) ^ 2 := by
  have _hreuse := @op3393_interlacing_bound_not_attained_of_coprime
  set k := p / 2 + 1 with hk
  have hk3 : 3 ≤ k := by omega
  have hpk : p + 1 < 2 * k := by obtain ⟨r, hr⟩ := hev; omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  by_contra hnot
  have hlow : ∀ w : Fin k ⊕ Fin k → ℝ,
      (∀ u v, s(u, v) ∈ F →
        op3393_x n k (fun i => w (Sum.inl i)) (fun i => w (Sum.inr i)) u =
          op3393_x n k (fun i => w (Sum.inl i)) (fun i => w (Sum.inr i)) v) →
      ∀ i : Fin k, (i : ℕ) + 1 < k → w (Sum.inl i) = 0 ∧ w (Sum.inr i) = 0 := by
    intro w hconst i hi
    by_contra hcon
    exact hnot (op3393_case1 n k hn (by omega) F _ _ hconst i hi (by tauto))
  set l : Fin k := ⟨k - 1, by omega⟩ with hl
  have hzero : ∀ w : Fin k ⊕ Fin k → ℝ, w ≠ 0 →
      (∀ i : Fin k, (i : ℕ) + 1 < k → w (Sum.inl i) = 0 ∧ w (Sum.inr i) = 0) →
      w (Sum.inl l) ≠ 0 ∨ w (Sum.inr l) ≠ 0 := by
    intro w hw0 hlw
    by_contra hcon
    apply hw0
    funext c
    rcases c with i | i
    · by_cases hi : i = l
      · rw [hi]; simp only [Pi.zero_apply]; tauto
      · have hi' : (i : ℕ) + 1 < k := by
          have := i.isLt
          have : (i : ℕ) ≠ k - 1 := fun h => hi (Fin.ext h)
          omega
        exact (hlw i hi').1
    · by_cases hi : i = l
      · rw [hi]; simp only [Pi.zero_apply]; tauto
      · have hi' : (i : ℕ) + 1 < k := by
          have := i.isLt
          have : (i : ℕ) ≠ k - 1 := fun h => hi (Fin.ext h)
          omega
        exact (hlw i hi').2
  -- the sine mode k is constant on every added edge
  have hsin : ∀ u v : Fin n, s(u, v) ∈ F →
      Real.sin (2 * Real.pi * (k : ℝ) * ((u : ℕ) : ℝ) / (n : ℝ)) =
        Real.sin (2 * Real.pi * (k : ℝ) * ((v : ℕ) : ℝ) / (n : ℝ)) := by
    intro u v huv
    obtain ⟨w, hw0, hwc, hconst⟩ := op3393_kernel_with_zero n k p F hF hpk (Sum.inl l)
    have hlw := hlow w hconst
    have hb : w (Sum.inr l) ≠ 0 := by
      rcases hzero w hw0 hlw with h | h
      · exact absurd hwc h
      · exact h
    have h := hconst u v huv
    rw [op3393_pure n k (by omega) w hlw, op3393_pure n k (by omega) w hlw] at h
    simp only [op3393_mode] at h
    rw [show w (Sum.inl (⟨k - 1, by omega⟩ : Fin k)) = 0 from hwc] at h
    simp only [zero_mul, zero_add] at h
    exact mul_left_cancel₀ hb h
  have hcos : ∀ u v : Fin n, s(u, v) ∈ F →
      Real.cos (2 * Real.pi * (k : ℝ) * ((u : ℕ) : ℝ) / (n : ℝ)) =
        Real.cos (2 * Real.pi * (k : ℝ) * ((v : ℕ) : ℝ) / (n : ℝ)) := by
    intro u v huv
    obtain ⟨w, hw0, hwc, hconst⟩ := op3393_kernel_with_zero n k p F hF hpk (Sum.inr l)
    have hlw := hlow w hconst
    have ha : w (Sum.inl l) ≠ 0 := by
      rcases hzero w hw0 hlw with h | h
      · exact h
      · exact absurd hwc h
    have h := hconst u v huv
    rw [op3393_pure n k (by omega) w hlw, op3393_pure n k (by omega) w hlw] at h
    simp only [op3393_mode] at h
    rw [show w (Sum.inr (⟨k - 1, by omega⟩ : Fin k)) = 0 from hwc] at h
    simp only [zero_mul, add_zero] at h
    exact mul_left_cancel₀ ha h
  -- hence n divides k (v - u) on every added edge
  have hdvd : ∀ u v : Fin n, s(u, v) ∈ F →
      (n : ℤ) ∣ (((v : ℕ) : ℤ) - ((u : ℕ) : ℤ)) * (k : ℤ) := by
    intro u v huv
    have hang : ((2 * Real.pi * (k : ℝ) * ((v : ℕ) : ℝ) / (n : ℝ) : ℝ) : Real.Angle) =
        ((2 * Real.pi * (k : ℝ) * ((u : ℕ) : ℝ) / (n : ℝ) : ℝ) : Real.Angle) := by
      apply Real.Angle.cos_sin_inj
      · exact (hcos u v huv).symm
      · exact (hsin u v huv).symm
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
    have e3 : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hnR
    have e : (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * (k : ℝ) = m * n := by
      have h2 : 2 * Real.pi * ((((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) * (k : ℝ) - m * n) = 0 := by
        linear_combination (n : ℝ) * hm +
          (2 * Real.pi * k * u - 2 * Real.pi * k * v) * e3
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h (by positivity)
      · linarith
    have eZ : (((v : ℕ) : ℤ) - ((u : ℕ) : ℤ)) * (k : ℤ) = m * n := by exact_mod_cast e
    exact ⟨m, by rw [eZ]; ring⟩
  -- the gcd mode
  set d : ℕ := Int.gcd (n : ℤ) (k : ℤ) with hd
  have hdpos : 0 < d := Int.gcd_pos_of_ne_zero_left _ (by exact_mod_cast (by omega : n ≠ 0))
  have hdk : d ∣ k := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  have hdn : d ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _)
  have hdlt : d < k := by
    have hle : d ≤ k := Nat.le_of_dvd (by omega) hdk
    rcases Nat.lt_or_ge d k with h | h
    · exact h
    · exact absurd (by rw [← le_antisymm hle h]; exact hdn) hnd
  have hbez : (d : ℤ) = (n : ℤ) * Int.gcdA n k + (k : ℤ) * Int.gcdB n k :=
    Int.gcd_eq_gcd_ab _ _
  set i0 : Fin k := ⟨d - 1, by omega⟩ with hi0
  have hi01 : (i0 : ℕ) + 1 = d := by simp only [hi0]; omega
  set a' : Fin k → ℝ := Pi.single i0 1 with ha'
  set b' : Fin k → ℝ := 0 with hb'
  have hx' : ∀ u : Fin n, op3393_x n k a' b' u =
      Real.cos (2 * Real.pi * (d : ℝ) * ((u : ℕ) : ℝ) / (n : ℝ)) := by
    intro u
    simp only [op3393_x, Finset.sum_apply]
    rw [Finset.sum_eq_single i0]
    · simp only [op3393_mode, ha', hb', Pi.single_eq_same, Pi.zero_apply, hi01]
      ring
    · intro i _ hi
      simp only [op3393_mode, ha', hb', Pi.zero_apply]
      rw [Pi.single_eq_of_ne hi]
      ring
    · simp
  apply hnot
  apply op3393_case1 n k hn (by omega) F a' b' _ i0 (by omega)
    (Or.inl (by simp only [ha', Pi.single_eq_same]; exact one_ne_zero))
  intro u v huv
  rw [hx', hx']
  obtain ⟨t, ht⟩ := hdvd u v huv
  have hZ : (d : ℤ) * (((v : ℕ) : ℤ) - ((u : ℕ) : ℤ)) =
      (n : ℤ) * (Int.gcdA n k * (((v : ℕ) : ℤ) - ((u : ℕ) : ℤ)) + Int.gcdB n k * t) := by
    rw [hbez]
    linear_combination (Int.gcdB (n : ℤ) (k : ℤ)) * ht
  have hR : (d : ℝ) * (((v : ℕ) : ℝ) - ((u : ℕ) : ℝ)) =
      (n : ℝ) * ((Int.gcdA n k * (((v : ℕ) : ℤ) - ((u : ℕ) : ℤ)) + Int.gcdB n k * t : ℤ) : ℝ) := by
    exact_mod_cast hZ
  have e3 : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hnR
  have harg : 2 * Real.pi * (d : ℝ) * ((v : ℕ) : ℝ) / (n : ℝ) =
      2 * Real.pi * (d : ℝ) * ((u : ℕ) : ℝ) / (n : ℝ) +
        ((Int.gcdA n k * (((v : ℕ) : ℤ) - ((u : ℕ) : ℤ)) + Int.gcdB n k * t : ℤ) : ℝ) *
          (2 * Real.pi) := by
    linear_combination (2 * Real.pi * (n : ℝ)⁻¹) * hR +
      (2 * Real.pi * ((Int.gcdA n k * (((v : ℕ) : ℤ) - ((u : ℕ) : ℤ)) + Int.gcdB n k * t : ℤ) : ℝ))
        * e3
  rw [harg, Real.cos_add_int_mul_two_pi]
