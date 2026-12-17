import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainResolventIntervalComparability
import AFTD.Kb.Physics.SpringChainDilatedSpectralData
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# spring_chain_resolvent_energy_comparison

Topic: classical_mechanics   Node: 5dbb75de937c

Provenance: helper lemma. OP-3551, uniform contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Extending the length-independent argument to gap cap three.

Under the hypotheses of the interval resolvent comparison, the zero weights and all ordinary squared polynomial norms through degree n/2 are comparable in both directions by a constant independent of n. For ordinary energy choose a larger than all squared nodes. For the zero atom apply the comparison to the constant polynomial, multiply by a and let a decrease to zero.
-/

theorem spring_chain_resolvent_energy_comparison (C : ℝ) (pc : 1 ≤ C) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {n : ℕ}, 1 ≤ n →
    ∀ {u v m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ},
    ∀ (V : CradleCuts.Spectral (fun i => u i^2) m k)
      (W : CradleCuts.Spectral (fun i => v i^2) M K),
    u 0=0 → v 0=0 →
    (∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ u j-u i) →
    (∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ v j-v i) →
    (∀ j, |v j-u j| ≤ 4) →
    (∀ σ : ℝ, σ^2=1 → ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then v l-u l else 0)| ≤
        C*Real.sqrt ((j.val:ℝ)+1-i.val)) →
    ∀ c : ℝ, 0<c →
    c*(W.p 0*CradleWave.P (fun i => v i^2))=V.p 0*CradleWave.P (fun i => u i^2) →
    (c*W.p 0 ≤ R*V.p 0 ∧ V.p 0 ≤ R*(c*W.p 0)) ∧
    ∀ f : Polynomial ℝ, 2*f.natDegree ≤ n →
      let X := ∑ j, V.p j*f.eval (u j^2)^2
      let Y := c*(∑ j, W.p j*f.eval (v j^2)^2)
      X ≤ R*Y ∧ Y ≤ R*X := by
  rcases spring_chain_resolvent_interval_comparability C pc with ⟨R0, hR0, hcomp⟩
  refine ⟨2*R0, by linarith, ?_⟩
  intro n hn u v m M k K V W hu0 hv0 hgu hgv hshift hpar c hc hscale
  have h1 : ∀ a : ℝ, 0 < a → ∀ p : Polynomial ℝ, 2*p.natDegree ≤ n →
      c * ∑ j, W.p j / (v j ^ 2 + a) * (p.eval (v j ^ 2))^2 ≤
        R0 * ∑ j, V.p j / (u j ^ 2 + a) * (p.eval (u j ^ 2))^2 :=
    fun a ha p hp => hcomp hn V W hu0 hv0 hgu hgv hshift hpar c hc hscale a ha p hp
  have hpar' : ∀ σ : ℝ, σ^2=1 → ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then u l-v l else 0)| ≤
        C*Real.sqrt ((j.val:ℝ)+1-i.val) := by
    intro σ hσ i j hij
    have h := hpar σ hσ i j hij
    have heq : (∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then u l-v l else 0))
        = -(∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then v l-u l else 0)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro l hl
      split_ifs <;> ring
    rw [heq, abs_neg]
    exact h
  have hshift' : ∀ j, |u j - v j| ≤ 4 := by
    intro j; rw [abs_sub_comm]; exact hshift j
  have hscale' : (1/c) * (V.p 0 * CradleWave.P (fun i => u i^2)) =
      W.p 0 * CradleWave.P (fun i => v i^2) := by
    have hcne : c ≠ 0 := ne_of_gt hc
    field_simp [hcne]
    linarith [hscale]
  have h2 : ∀ a : ℝ, 0 < a → ∀ p : Polynomial ℝ, 2*p.natDegree ≤ n →
      (1/c) * ∑ j, V.p j / (u j ^ 2 + a) * (p.eval (u j ^ 2))^2 ≤
        R0 * ∑ j, W.p j / (v j ^ 2 + a) * (p.eval (v j ^ 2))^2 :=
    fun a ha p hp =>
      hcomp hn W V hv0 hu0 hgv hgu hshift' hpar' (1/c) (one_div_pos.mpr hc) hscale' a ha p hp
  have limit_ineq : ∀ {X Y K : ℝ}, 0 ≤ K → (∀ a : ℝ, 0 < a → X ≤ Y + K*a) → X ≤ Y := by
    intro X Y K hK h
    apply le_of_forall_pos_le_add
    intro ε hε
    have hden : 0 < K + 1 := by linarith
    have ha : 0 < ε / (K+1) := div_pos hε hden
    have hh := h _ ha
    have hdiv : K / (K+1) ≤ 1 := by
      rw [div_le_one hden]; linarith
    have hmul : ε * (K/(K+1)) ≤ ε * 1 := mul_le_mul_of_nonneg_left hdiv (le_of_lt hε)
    have heq : K * (ε/(K+1)) = ε * (K/(K+1)) := by ring
    rw [heq] at hh
    linarith
  have hR0pos : 0 < R0 := lt_of_lt_of_le zero_lt_one hR0
  have hp1 : 2 * (1 : Polynomial ℝ).natDegree ≤ n := by
    simp only [Polynomial.natDegree_one]; omega
  have hzero1 : c * W.p 0 ≤ R0 * V.p 0 := by
    let BV : ℝ := 10000 * ∑ j : Fin (n+1), V.p j
    have hBV : 0 ≤ BV := by
      dsimp [BV]
      have hpos : 0 < ∑ j : Fin (n+1), V.p j := by
        apply Finset.sum_pos (fun i _ => V.pp i)
        exact ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩
      positivity
    apply limit_ineq (K := R0 * BV) (mul_nonneg (le_of_lt hR0pos) hBV)
    intro a ha
    have hineq := h1 a ha 1 hp1
    simp only [Polynomial.eval_one, one_pow, mul_one] at hineq
    let SV : ℝ := ∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0, V.p j / (u j ^ 2 + a)
    let SW : ℝ := ∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0, W.p j / (v j ^ 2 + a)
    have hsplitW : (∑ j : Fin (n+1), W.p j / (v j ^ 2 + a)) = W.p 0 / a + SW := by
      dsimp only [SW]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n+1)))]
      simp [hv0]
    have hsplitV : (∑ j : Fin (n+1), V.p j / (u j ^ 2 + a)) = V.p 0 / a + SV := by
      dsimp only [SV]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n+1)))]
      simp [hu0]
    have hineq' : c * (W.p 0 / a + SW) ≤ R0 * (V.p 0 / a + SV) := by
      rw [hsplitW, hsplitV] at hineq
      exact hineq
    have hSW_nonneg : 0 ≤ SW := by
      dsimp only [SW]
      apply Finset.sum_nonneg
      intro j hj
      exact div_nonneg (le_of_lt (W.pp j)) (by nlinarith [sq_nonneg (v j), ha])
    have hSV_le_BV : SV ≤ BV := by
      dsimp only [SV, BV]
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0,
          V.p j / (u j ^ 2 + a) ≤ 10000 * V.p j := by
        intro j hj
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        have h1j : (1:ℝ)/100 ≤ u j := by
          have h0j : (0 : Fin (n+1)) ≤ j := by
            change (0:ℕ) ≤ j.val
            exact Nat.zero_le _
          have h := hgu 0 j h0j
          have hjval : (1:ℝ) ≤ (j.val : ℝ) := by
            have hvj : j.val ≠ 0 := by
              intro hc'
              exact hj0 (Fin.ext (by simpa using hc'))
            exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hvj)
          simp only [Fin.val_zero, Nat.cast_zero, sub_zero, hu0, sub_zero] at h
          have : (1:ℝ)/100 ≤ (j.val:ℝ)/100 :=
            div_le_div_of_nonneg_right hjval (by norm_num)
          linarith
        have hu2 : (1:ℝ)/10000 ≤ u j ^ 2 := by
          have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100) h1j 2
          norm_num at hsq
          exact hsq
        have hden : 0 < u j ^ 2 + a := by nlinarith [sq_nonneg (u j), ha]
        have hinv : 1 / (u j ^ 2 + a) ≤ 10000 := by
          have hge : (1:ℝ)/10000 ≤ u j ^ 2 + a := by linarith
          calc 1 / (u j ^ 2 + a) ≤ 1 / ((1:ℝ)/10000) :=
                one_div_le_one_div_of_le (by norm_num) hge
            _ = 10000 := by norm_num
        have hpj : 0 ≤ V.p j := le_of_lt (V.pp j)
        calc V.p j / (u j ^ 2 + a) = V.p j * (1/(u j ^ 2 + a)) := by ring
          _ ≤ V.p j * 10000 := mul_le_mul_of_nonneg_left hinv hpj
          _ = 10000 * V.p j := by ring
      have hsumle := Finset.sum_le_sum (fun j hj => hterm j hj)
      have hsum_eq : (∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0, 10000 * V.p j)
          = 10000 * ∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0, V.p j := by
        rw [Finset.mul_sum]
      have hsub : (∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0, V.p j)
          ≤ ∑ j : Fin (n+1), V.p j := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin (n+1)))]
        linarith [V.pp 0]
      calc (∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0,
              V.p j / (u j ^ 2 + a))
          ≤ ∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0, 10000 * V.p j := hsumle
        _ = 10000 * ∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0, V.p j := hsum_eq
        _ ≤ 10000 * ∑ j : Fin (n+1), V.p j :=
            mul_le_mul_of_nonneg_left hsub (by norm_num)
    have hstep1 : c * (W.p 0 / a) ≤ R0 * (V.p 0 / a + SV) := by
      have hle : W.p 0 / a ≤ W.p 0 / a + SW := by linarith
      have haux := mul_le_mul_of_nonneg_left hle (le_of_lt hc)
      linarith
    have hstep2 : c * W.p 0 ≤ R0 * (V.p 0 + a * SV) := by
      have h := mul_le_mul_of_nonneg_left hstep1 (le_of_lt ha)
      have hleft : a * (c * (W.p 0 / a)) = c * W.p 0 := by
        field_simp [ne_of_gt ha]
      have hright : a * (R0 * (V.p 0 / a + SV)) = R0 * (V.p 0 + a * SV) := by
        field_simp [ne_of_gt ha]
      rwa [hleft, hright] at h
    have hfinal : c * W.p 0 ≤ R0 * V.p 0 + (R0 * BV) * a := by
      have hmul : R0 * a * SV ≤ R0 * a * BV :=
        mul_le_mul_of_nonneg_left hSV_le_BV
          (mul_nonneg (le_of_lt hR0pos) (le_of_lt ha))
      have hexp : R0 * (V.p 0 + a * SV) = R0 * V.p 0 + R0 * a * SV := by ring
      rw [hexp] at hstep2
      nlinarith [hstep2, hmul]
    exact hfinal
  have hzero2 : V.p 0 ≤ c * R0 * W.p 0 := by
    let BW : ℝ := 10000 * ∑ j : Fin (n+1), W.p j
    have hBW : 0 ≤ BW := by
      dsimp [BW]
      have hpos : 0 < ∑ j : Fin (n+1), W.p j := by
        apply Finset.sum_pos (fun i _ => W.pp i)
        exact ⟨⟨0, Nat.succ_pos n⟩, Finset.mem_univ _⟩
      positivity
    apply limit_ineq (K := c * R0 * BW)
      (mul_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt hR0pos)) hBW)
    intro a ha
    have hineq := h2 a ha 1 hp1
    simp only [Polynomial.eval_one, one_pow, mul_one] at hineq
    have hineq_c : (∑ j : Fin (n+1), V.p j / (u j ^ 2 + a)) ≤
        c * R0 * (∑ j : Fin (n+1), W.p j / (v j ^ 2 + a)) := by
      have hmul := mul_le_mul_of_nonneg_left hineq (le_of_lt hc)
      have hleft : c * ((1/c) * ∑ j : Fin (n+1), V.p j / (u j ^ 2 + a)) =
          ∑ j : Fin (n+1), V.p j / (u j ^ 2 + a) := by
        field_simp [ne_of_gt hc]
      have hright : c * (R0 * ∑ j : Fin (n+1), W.p j / (v j ^ 2 + a)) =
          c * R0 * ∑ j : Fin (n+1), W.p j / (v j ^ 2 + a) := by ring
      rwa [hleft, hright] at hmul
    let SV : ℝ := ∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0, V.p j / (u j ^ 2 + a)
    let SW : ℝ := ∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0, W.p j / (v j ^ 2 + a)
    have hsplitV : (∑ j : Fin (n+1), V.p j / (u j ^ 2 + a)) = V.p 0 / a + SV := by
      dsimp only [SV]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n+1)))]
      simp [hu0]
    have hsplitW : (∑ j : Fin (n+1), W.p j / (v j ^ 2 + a)) = W.p 0 / a + SW := by
      dsimp only [SW]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n+1)))]
      simp [hv0]
    have hineq' : V.p 0 / a + SV ≤ c * R0 * (W.p 0 / a + SW) := by
      rw [hsplitV, hsplitW] at hineq_c
      exact hineq_c
    have hSV_nonneg : 0 ≤ SV := by
      dsimp only [SV]
      apply Finset.sum_nonneg
      intro j hj
      exact div_nonneg (le_of_lt (V.pp j)) (by nlinarith [sq_nonneg (u j), ha])
    have hstep : V.p 0 / a ≤ c * R0 * (W.p 0 / a) + c * R0 * SW := by
      have hexp : c * R0 * (W.p 0 / a + SW) =
          c * R0 * (W.p 0 / a) + c * R0 * SW := by ring
      rw [hexp] at hineq'
      linarith [hineq', hSV_nonneg]
    have hstep2 : V.p 0 ≤ a * (c * R0 * (W.p 0 / a) + c * R0 * SW) := by
      have h := mul_le_mul_of_nonneg_left hstep (le_of_lt ha)
      have hleft : a * (V.p 0 / a) = V.p 0 := by field_simp [ne_of_gt ha]
      rwa [hleft] at h
    have hSW_le_BW : SW ≤ BW := by
      dsimp only [SW, BW]
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0,
          W.p j / (v j ^ 2 + a) ≤ 10000 * W.p j := by
        intro j hj
        have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
        have h1j : (1:ℝ)/100 ≤ v j := by
          have h0j : (0 : Fin (n+1)) ≤ j := by
            change (0:ℕ) ≤ j.val
            exact Nat.zero_le _
          have h := hgv 0 j h0j
          have hjval : (1:ℝ) ≤ (j.val : ℝ) := by
            have hvj : j.val ≠ 0 := by
              intro hc'
              exact hj0 (Fin.ext (by simpa using hc'))
            exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hvj)
          simp only [Fin.val_zero, Nat.cast_zero, sub_zero, hv0, sub_zero] at h
          have : (1:ℝ)/100 ≤ (j.val:ℝ)/100 :=
            div_le_div_of_nonneg_right hjval (by norm_num)
          linarith
        have hv2 : (1:ℝ)/10000 ≤ v j ^ 2 := by
          have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/100) h1j 2
          norm_num at hsq
          exact hsq
        have hden : 0 < v j ^ 2 + a := by nlinarith [sq_nonneg (v j), ha]
        have hinv : 1 / (v j ^ 2 + a) ≤ 10000 := by
          have hge : (1:ℝ)/10000 ≤ v j ^ 2 + a := by linarith
          calc 1 / (v j ^ 2 + a) ≤ 1 / ((1:ℝ)/10000) :=
                one_div_le_one_div_of_le (by norm_num) hge
            _ = 10000 := by norm_num
        have hpj : 0 ≤ W.p j := le_of_lt (W.pp j)
        calc W.p j / (v j ^ 2 + a) = W.p j * (1/(v j ^ 2 + a)) := by ring
          _ ≤ W.p j * 10000 := mul_le_mul_of_nonneg_left hinv hpj
          _ = 10000 * W.p j := by ring
      have hsumle := Finset.sum_le_sum (fun j hj => hterm j hj)
      have hsum_eq : (∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0, 10000 * W.p j)
          = 10000 * ∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0, W.p j := by
        rw [Finset.mul_sum]
      have hsub : (∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0, W.p j)
          ≤ ∑ j : Fin (n+1), W.p j := by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin (n+1)))]
        linarith [W.pp 0]
      calc (∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0,
              W.p j / (v j ^ 2 + a))
          ≤ ∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0, 10000 * W.p j := hsumle
        _ = 10000 * ∑ j ∈ (Finset.univ : Finset (Fin (n+1))).erase 0, W.p j := hsum_eq
        _ ≤ 10000 * ∑ j : Fin (n+1), W.p j :=
            mul_le_mul_of_nonneg_left hsub (by norm_num)
    have hfinal : V.p 0 ≤ c * R0 * W.p 0 + (c * R0 * BW) * a := by
      have hSWa : a * (c * R0 * (W.p 0 / a) + c * R0 * SW) =
          c * R0 * W.p 0 + c * R0 * SW * a := by
        field_simp [ne_of_gt ha]
      rw [hSWa] at hstep2
      have hmul : c * R0 * SW * a ≤ c * R0 * BW * a := by
        have hcoef : 0 ≤ c * R0 * a :=
          mul_nonneg (mul_nonneg (le_of_lt hc) (le_of_lt hR0pos)) (le_of_lt ha)
        have hh := mul_le_mul_of_nonneg_left hSW_le_BW hcoef
        nlinarith [hh]
      nlinarith [hstep2, hmul]
    exact hfinal
  constructor
  · constructor
    · nlinarith [hzero1, V.pp 0, hR0pos]
    · have hnonneg : 0 ≤ R0 * (c * W.p 0) :=
        mul_nonneg (le_of_lt hR0pos) (mul_nonneg (le_of_lt hc) (le_of_lt (W.pp 0)))
      have heq : c * R0 * W.p 0 = R0 * (c * W.p 0) := by ring
      rw [heq] at hzero2
      nlinarith [hzero2, hnonneg]
  · intro f hf
    dsimp only
    let a : ℝ := 1 + ∑ j : Fin (n+1), (u j ^ 2 + v j ^ 2)
    have ha : 0 < a := by
      have hnn : 0 ≤ ∑ j : Fin (n+1), (u j ^ 2 + v j ^ 2) := by
        apply Finset.sum_nonneg
        intro j _
        nlinarith [sq_nonneg (u j), sq_nonneg (v j)]
      dsimp [a]; linarith
    have hua : ∀ j, u j ^ 2 ≤ a := by
      intro j
      have hmem : j ∈ (Finset.univ : Finset (Fin (n+1))) := Finset.mem_univ j
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (n+1))), 0 ≤ u i ^ 2 + v i ^ 2 := by
        intro i _; nlinarith [sq_nonneg (u i), sq_nonneg (v i)]
      have h1 := Finset.single_le_sum hnonneg hmem
      have : u j ^ 2 ≤ u j ^ 2 + v j ^ 2 := by nlinarith [sq_nonneg (v j)]
      dsimp [a]; linarith
    have hva : ∀ j, v j ^ 2 ≤ a := by
      intro j
      have hmem : j ∈ (Finset.univ : Finset (Fin (n+1))) := Finset.mem_univ j
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (n+1))), 0 ≤ u i ^ 2 + v i ^ 2 := by
        intro i _; nlinarith [sq_nonneg (u i), sq_nonneg (v i)]
      have h1 := Finset.single_le_sum hnonneg hmem
      have : v j ^ 2 ≤ u j ^ 2 + v j ^ 2 := by nlinarith [sq_nonneg (u j)]
      dsimp [a]; linarith
    have hVlo : ∀ j, 1/(2*a) ≤ 1/(u j ^ 2 + a) := by
      intro j
      have hpos : 0 < u j ^ 2 + a := by nlinarith [sq_nonneg (u j), ha]
      exact one_div_le_one_div_of_le hpos (by linarith [hua j])
    have hVhi : ∀ j, 1/(u j ^ 2 + a) ≤ 1/a := by
      intro j
      exact one_div_le_one_div_of_le ha (by linarith [sq_nonneg (u j)])
    have hWlo : ∀ j, 1/(2*a) ≤ 1/(v j ^ 2 + a) := by
      intro j
      have hpos : 0 < v j ^ 2 + a := by nlinarith [sq_nonneg (v j), ha]
      exact one_div_le_one_div_of_le hpos (by linarith [hva j])
    have hWhi : ∀ j, 1/(v j ^ 2 + a) ≤ 1/a := by
      intro j
      exact one_div_le_one_div_of_le ha (by linarith [sq_nonneg (v j)])
    set OV : ℝ := ∑ j : Fin (n+1), V.p j * (f.eval (u j ^ 2))^2 with hOV
    set OW : ℝ := ∑ j : Fin (n+1), W.p j * (f.eval (v j ^ 2))^2 with hOW
    set DV : ℝ := ∑ j : Fin (n+1), V.p j / (u j ^ 2 + a) * (f.eval (u j ^ 2))^2 with hDV
    set DW : ℝ := ∑ j : Fin (n+1), W.p j / (v j ^ 2 + a) * (f.eval (v j ^ 2))^2 with hDW
    change OV ≤ 2*R0 * (c * OW) ∧ c * OW ≤ 2*R0 * OV
    have h1a : c * DW ≤ R0 * DV := by
      rw [hDW, hDV]; exact h1 a ha f hf
    have h2a : (1/c) * DV ≤ R0 * DW := by
      rw [hDV, hDW]; exact h2 a ha f hf
    have DVlower : (1/(2*a)) * OV ≤ DV := by
      rw [hOV, hDV]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hpj : 0 ≤ V.p j := le_of_lt (V.pp j)
      have hsq : 0 ≤ (f.eval (u j ^ 2)) ^ 2 := sq_nonneg _
      calc (1/(2*a)) * (V.p j * (f.eval (u j ^ 2)) ^ 2)
          ≤ (1/(u j ^ 2 + a)) * (V.p j * (f.eval (u j ^ 2)) ^ 2) :=
            mul_le_mul_of_nonneg_right (hVlo j) (mul_nonneg hpj hsq)
        _ = V.p j / (u j ^ 2 + a) * (f.eval (u j ^ 2)) ^ 2 := by ring
    have DVupper : DV ≤ (1/a) * OV := by
      rw [hOV, hDV]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hpj : 0 ≤ V.p j := le_of_lt (V.pp j)
      have hsq : 0 ≤ (f.eval (u j ^ 2)) ^ 2 := sq_nonneg _
      calc V.p j / (u j ^ 2 + a) * (f.eval (u j ^ 2)) ^ 2
          = (1/(u j ^ 2 + a)) * (V.p j * (f.eval (u j ^ 2)) ^ 2) := by ring
        _ ≤ (1/a) * (V.p j * (f.eval (u j ^ 2)) ^ 2) :=
            mul_le_mul_of_nonneg_right (hVhi j) (mul_nonneg hpj hsq)
    have DWlower : (1/(2*a)) * OW ≤ DW := by
      rw [hOW, hDW]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hpj : 0 ≤ W.p j := le_of_lt (W.pp j)
      have hsq : 0 ≤ (f.eval (v j ^ 2)) ^ 2 := sq_nonneg _
      calc (1/(2*a)) * (W.p j * (f.eval (v j ^ 2)) ^ 2)
          ≤ (1/(v j ^ 2 + a)) * (W.p j * (f.eval (v j ^ 2)) ^ 2) :=
            mul_le_mul_of_nonneg_right (hWlo j) (mul_nonneg hpj hsq)
        _ = W.p j / (v j ^ 2 + a) * (f.eval (v j ^ 2)) ^ 2 := by ring
    have DWupper : DW ≤ (1/a) * OW := by
      rw [hOW, hDW]
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hpj : 0 ≤ W.p j := le_of_lt (W.pp j)
      have hsq : 0 ≤ (f.eval (v j ^ 2)) ^ 2 := sq_nonneg _
      calc W.p j / (v j ^ 2 + a) * (f.eval (v j ^ 2)) ^ 2
          = (1/(v j ^ 2 + a)) * (W.p j * (f.eval (v j ^ 2)) ^ 2) := by ring
        _ ≤ (1/a) * (W.p j * (f.eval (v j ^ 2)) ^ 2) :=
            mul_le_mul_of_nonneg_right (hWhi j) (mul_nonneg hpj hsq)
    constructor
    · have DVle : DV ≤ c * R0 * DW := by
        have h := mul_le_mul_of_nonneg_left h2a (le_of_lt hc)
        have hleft : c * ((1/c) * DV) = DV := by field_simp [ne_of_gt hc]
        have hright : c * (R0 * DW) = c * R0 * DW := by ring
        rwa [hleft, hright] at h
      have hDWle : c * R0 * DW ≤ c * R0 * (1/a) * OW := by
        have := mul_le_mul_of_nonneg_left DWupper
          (mul_nonneg (le_of_lt hc) (le_of_lt hR0pos))
        nlinarith [this]
      have OVle : (1/(2*a)) * OV ≤ c * R0 * (1/a) * OW := by
        calc (1/(2*a)) * OV ≤ DV := DVlower
          _ ≤ c * R0 * DW := DVle
          _ ≤ c * R0 * (1/a) * OW := hDWle
      have hmul := mul_le_mul_of_nonneg_left OVle
        (by positivity : (0:ℝ) ≤ 2*a)
      have hleft : (2*a) * ((1/(2*a)) * OV) = OV := by field_simp [ne_of_gt ha]
      have hright : (2*a) * (c * R0 * (1/a) * OW) = 2*R0*(c*OW) := by
        field_simp [ne_of_gt ha]
      rwa [hleft, hright] at hmul
    · have hmul : c * ((1/(2*a)) * OW) ≤ c * DW :=
        mul_le_mul_of_nonneg_left DWlower (le_of_lt hc)
      have hDVle : R0 * DV ≤ R0 * ((1/a) * OV) :=
        mul_le_mul_of_nonneg_left DVupper (le_of_lt hR0pos)
      have cOWle : c * (1/(2*a)) * OW ≤ R0 * (1/a) * OV := by
        nlinarith [hmul, h1a, hDVle]
      have hmul2 := mul_le_mul_of_nonneg_left cOWle
        (by positivity : (0:ℝ) ≤ 2*a)
      have hleft : (2*a) * (c * (1/(2*a)) * OW) = c * OW := by
        field_simp [ne_of_gt ha]
      have hright : (2*a) * (R0 * (1/a) * OV) = 2*R0*OV := by
        field_simp [ne_of_gt ha]
      rwa [hleft, hright] at hmul2
