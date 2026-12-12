import AFTD.Prelude
import AFTD.Kb.Tcs.IsMaximizingCanonicalCaterpillarDiam
import AFTD.Kb.Tcs.CanonicalCaterpillarAsymptoticConstant
import AFTD.Kb.Tcs.CanonicalCaterpillarCandidateFormula
import AFTD.Kb.Tcs.CanonicalCaterpillarFeasibleDiams
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# op_3500_asymptotic_constant_limit

Topic: graphs   Node: 9c0eed99638a

Provenance: formalization of a published result. Source: arXiv:2612.16448 Sec. 7, para. 2

Open Problem OP-3500: for every natural number Δ with 4 ≤ Δ, and every sequence D : ℕ → ℕ such that for all n ≥ Δ + 1, `is_maximizing_canonical_caterpillar_diam n Δ (D n)` holds, the sequence of ratios `fun n ↦ ((D n : ℝ)) / (n : ℝ)` tends along `Filter.atTop` to `nhds ((canonical_caterpillar_asymptotic_constant Δ : ℚ) : ℝ)`.
-/

noncomputable def op_3500_asymptotic_constant_limit_A (k : ℕ) : ℝ :=
  (k:ℝ) + 1/((k:ℝ)+2) - 1/2

noncomputable def op_3500_asymptotic_constant_limit_Ac (Δ : ℕ) : ℝ :=
  ((Δ : ℝ) - 2) + 1 / (Δ : ℝ) - 1 / 2

noncomputable def op_3500_asymptotic_constant_limit_kappa (Δ : ℕ) : ℝ :=
  (((Δ : ℝ) - 1) * (5 * (Δ : ℝ) - 7)) / (8 * ((Δ : ℝ) - 2) * (Δ : ℝ))

noncomputable def op_3500_asymptotic_constant_limit_lam (Δ : ℕ) : ℝ :=
  ((2 * (Δ : ℝ) - 1) * (2 * (Δ : ℝ) - 3)) / (4 * ((Δ : ℝ) - 2) * (Δ : ℝ))

noncomputable def op_3500_asymptotic_constant_limit_x0 (Δ : ℕ) : ℝ :=
  ((2 * (Δ : ℝ) - 1) * (2 * (Δ : ℝ) - 3)) / (((Δ : ℝ) - 1) * (5 * (Δ : ℝ) - 7))

noncomputable def op_3500_asymptotic_constant_limit_Dstar (Δ n : ℕ) : ℝ :=
  (op_3500_asymptotic_constant_limit_lam Δ * ((n:ℝ) - 1) - 1) / (2 * op_3500_asymptotic_constant_limit_kappa Δ)

noncomputable def op_3500_asymptotic_constant_limit_Phi (Δ : ℕ) (n D : ℕ) : ℝ :=
  3 / 8 * (D : ℝ) ^ 2 + ((n : ℝ) - (D : ℝ)) +
    op_3500_asymptotic_constant_limit_Ac Δ *
      (((n : ℝ) - (D : ℝ) - 1) / ((Δ : ℝ) - 2) * (D : ℝ) -
        ((n : ℝ) - (D : ℝ) - 1) ^ 2 / (4 * ((Δ : ℝ) - 2) ^ 2))

theorem op_3500_asymptotic_constant_limit_kappa_pos (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    0 < op_3500_asymptotic_constant_limit_kappa Δ := by
  have hΔ' : (4:ℝ) ≤ Δ := by exact_mod_cast hΔ
  unfold op_3500_asymptotic_constant_limit_kappa
  apply div_pos <;> nlinarith

theorem op_3500_asymptotic_constant_limit_x0_eq (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    op_3500_asymptotic_constant_limit_x0 Δ =
      op_3500_asymptotic_constant_limit_lam Δ / (2 * op_3500_asymptotic_constant_limit_kappa Δ) := by
  have hΔ' : (4:ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hc : (Δ : ℝ) - 2 ≠ 0 := by linarith
  have hD : (Δ:ℝ) ≠ 0 := by linarith
  have h5 : 5 * (Δ:ℝ) - 7 ≠ 0 := by linarith
  have h1 : (Δ:ℝ) - 1 ≠ 0 := by linarith
  unfold op_3500_asymptotic_constant_limit_x0 op_3500_asymptotic_constant_limit_lam
    op_3500_asymptotic_constant_limit_kappa
  field_simp
  ring

theorem op_3500_asymptotic_constant_limit_Dstar_eq (Δ : ℕ) (hΔ : 4 ≤ Δ) (n : ℕ) :
    op_3500_asymptotic_constant_limit_Dstar Δ n =
      op_3500_asymptotic_constant_limit_x0 Δ * (n:ℝ) -
        (op_3500_asymptotic_constant_limit_lam Δ + 1)/(2*op_3500_asymptotic_constant_limit_kappa Δ) := by
  have hk : op_3500_asymptotic_constant_limit_kappa Δ ≠ 0 := ne_of_gt (op_3500_asymptotic_constant_limit_kappa_pos Δ hΔ)
  have hx := op_3500_asymptotic_constant_limit_x0_eq Δ hΔ
  unfold op_3500_asymptotic_constant_limit_Dstar
  rw [hx]; field_simp; ring

theorem op_3500_asymptotic_constant_limit_x0_cast (Δ : ℕ) :
    ((canonical_caterpillar_asymptotic_constant Δ : ℚ) : ℝ) =
      op_3500_asymptotic_constant_limit_x0 Δ := by
  unfold canonical_caterpillar_asymptotic_constant op_3500_asymptotic_constant_limit_x0
  push_cast
  ring

theorem op_3500_asymptotic_constant_limit_phi_cast_expr (n Δ D : ℕ) :
    ((canonical_caterpillar_candidate_formula n Δ D : ℚ) : ℝ) =
      (3*(D:ℝ)^2 + 12*(D:ℝ) + ((D % 2 : ℕ):ℝ))/8
      + ((n - D - 1 : ℕ):ℝ)
      + op_3500_asymptotic_constant_limit_A (Δ-2) *
          ((((n - D - 1)/(Δ-2) : ℕ):ℝ)*(D:ℝ) - ((((n-D-1)/(Δ-2)+1)^2/4 : ℕ):ℝ))
      + op_3500_asymptotic_constant_limit_A ((n-D-1) % (Δ-2)) *
          ((D:ℝ) - ((((n-D-1)/(Δ-2)+2)/2 : ℕ)):ℝ) := by
  simp only [canonical_caterpillar_candidate_formula, op_3500_asymptotic_constant_limit_A]
  push_cast
  ring

theorem op_3500_asymptotic_constant_limit_Ac_eq_A (Δ : ℕ) (hΔ : 2 ≤ Δ) :
    op_3500_asymptotic_constant_limit_Ac Δ = op_3500_asymptotic_constant_limit_A (Δ-2) := by
  unfold op_3500_asymptotic_constant_limit_Ac op_3500_asymptotic_constant_limit_A
  have hcast : ((Δ-2:ℕ):ℝ) = (Δ:ℝ) - 2 := by rw [Nat.cast_sub hΔ]; norm_num
  rw [hcast]; norm_num

theorem op_3500_asymptotic_constant_limit_KR_cast (n D : ℕ) (h : D + 1 ≤ n) :
    ((n - D - 1 : ℕ):ℝ) = (n:ℝ) - (D:ℝ) - 1 := by
  have h1 : n - D - 1 = n - (D+1) := by omega
  rw [h1, Nat.cast_sub h]
  push_cast; ring

theorem op_3500_asymptotic_constant_limit_phi_sub_Phi_eq (Δ n D : ℕ) (hΔ : 4 ≤ Δ) (hD1 : D + 1 ≤ n) :
    ((canonical_caterpillar_candidate_formula n Δ D : ℚ) : ℝ) - op_3500_asymptotic_constant_limit_Phi Δ n D =
      (12*(D:ℝ) + ((D % 2 : ℕ):ℝ))/8
      + (((n - D - 1 : ℕ):ℝ) - ((n:ℝ) - (D:ℝ)))
      + op_3500_asymptotic_constant_limit_Ac Δ *
          ( (((n - D - 1)/(Δ-2) : ℕ):ℝ)*(D:ℝ) - ((((n-D-1)/(Δ-2)+1)^2/4 : ℕ):ℝ)
            - ((((n-D-1 : ℕ):ℝ)/((Δ:ℝ)-2))*(D:ℝ) - ((n-D-1:ℕ):ℝ)^2/(4*((Δ:ℝ)-2)^2)) )
      + op_3500_asymptotic_constant_limit_A ((n-D-1) % (Δ-2)) *
          ((D:ℝ) - ((((n-D-1)/(Δ-2)+2)/2 : ℕ)):ℝ) := by
  have hΔ2 : 2 ≤ Δ := by omega
  rw [op_3500_asymptotic_constant_limit_phi_cast_expr, op_3500_asymptotic_constant_limit_KR_cast n D hD1]
  unfold op_3500_asymptotic_constant_limit_Phi
  rw [op_3500_asymptotic_constant_limit_Ac_eq_A Δ hΔ2]
  ring

theorem op_3500_asymptotic_constant_limit_B_bound (Δ n D : ℕ) (hΔ : 4 ≤ Δ) (hn : 1 ≤ n) (hD1 : D + 1 ≤ n) :
    |( (((n - D - 1)/(Δ-2) : ℕ):ℝ)*(D:ℝ) - ((((n-D-1)/(Δ-2)+1)^2/4 : ℕ):ℝ)
       - ((((n-D-1 : ℕ):ℝ)/((Δ:ℝ)-2))*(D:ℝ) - ((n-D-1:ℕ):ℝ)^2/(4*((Δ:ℝ)-2)^2)) )| ≤ 5*(n:ℝ) := by
  have hΔ2 : 2 ≤ Δ := by omega
  have hΔR : (4:ℝ) ≤ (Δ:ℝ) := by exact_mod_cast hΔ
  have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hDle : (D:ℝ) ≤ (n:ℝ) := by
    have : D ≤ n := by omega
    exact_mod_cast this
  have hDnn : (0:ℝ) ≤ (D:ℝ) := by positivity
  set K : ℝ := ((n - D - 1 : ℕ):ℝ) with hK
  set q : ℝ := (((n - D - 1)/(Δ-2) : ℕ):ℝ) with hq
  set r : ℝ := (((n - D - 1)%(Δ-2) : ℕ):ℝ) with hr
  set F : ℝ := ((((n-D-1)/(Δ-2)+1)^2/4 : ℕ):ℝ) with hF
  set cr : ℝ := ((Δ:ℝ)-2) with hcr
  have hcrpos : 0 < cr := by rw [hcr]; linarith
  have hKdec : K = cr * q + r := by
    rw [hK, hq, hr, hcr]
    have hdm := Nat.div_add_mod (n - D - 1) (Δ - 2)
    have hcast : ((Δ:ℝ) - 2) * (((n - D - 1)/(Δ - 2) : ℕ):ℝ) + (((n - D - 1) % (Δ - 2) : ℕ):ℝ) = ((n - D - 1 : ℕ):ℝ) := by
      have h := congrArg (fun x : ℕ => (x:ℝ)) hdm
      push_cast at h ⊢
      rw [show ((Δ - 2 : ℕ):ℝ) = (Δ:ℝ) - 2 from by rw [Nat.cast_sub hΔ2]; norm_num] at h
      exact h
    exact hcast.symm
  have hrnn : 0 ≤ r := by rw [hr]; positivity
  have hrlt : r < cr := by
    rw [hr, hcr]
    exact_mod_cast Nat.mod_lt (n-D-1) (show 0 < Δ-2 by omega)
  have hqnn : 0 ≤ q := by rw [hq]; positivity
  have hqn : q ≤ (n:ℝ) := by
    rw [hq]
    have : (n-D-1)/(Δ-2) ≤ n := le_trans (Nat.div_le_self _ _) (by omega)
    exact_mod_cast this
  have hq1eq : ((((n - D - 1)/(Δ - 2):ℕ):ℝ) + 1)^2 = ((((n - D - 1)/(Δ - 2) + 1)^2 : ℕ):ℝ) := by
    push_cast; ring
  have hF1 : 4*F ≤ (q+1)^2 := by
    rw [hF, hq, hq1eq]
    exact_mod_cast Nat.mul_div_le (((n - D - 1)/(Δ - 2)+1)^2) 4
  have hF2 : (q+1)^2 ≤ 4*F + 3 := by
    rw [hF, hq, hq1eq]
    have : (((n - D - 1)/(Δ - 2)+1)^2 : ℕ) ≤ 4 * ((((n - D - 1)/(Δ - 2)+1)^2)/4) + 3 := by
      have hdm := Nat.div_add_mod (((n - D - 1)/(Δ - 2)+1)^2) 4
      have hmod := Nat.mod_lt (((n - D - 1)/(Δ - 2)+1)^2) (show 0 < 4 by norm_num)
      omega
    exact_mod_cast this
  have hBexp : q*(D:ℝ) - F - (K/cr*(D:ℝ) - K^2/(4*cr^2))
       = (-(r*(D:ℝ)/cr) + (q^2/4 - F) + (q*r/(2*cr)) + (r^2/(4*cr^2))) := by
    rw [hKdec]; field_simp; ring
  rw [hBexp]
  have e1 : |-(r*(D:ℝ)/cr)| ≤ (n:ℝ) := by
    have hrle : r/cr ≤ 1 := by rw [div_le_one hcrpos]; linarith
    have hrnnc : 0 ≤ r/cr := div_nonneg hrnn (le_of_lt hcrpos)
    have hrew : -(r*(D:ℝ)/cr) = -( (r/cr)*(D:ℝ)) := by ring
    rw [hrew, abs_neg, abs_of_nonneg (mul_nonneg hrnnc hDnn)]
    have hstep : (r/cr)*(D:ℝ) ≤ 1*(n:ℝ) := mul_le_mul hrle hDle hDnn (by norm_num)
    linarith
  have e2 : |q^2/4 - F| ≤ (n:ℝ) + 1 := by
    rw [abs_le]
    constructor
    · nlinarith [hF1, hqn, hqnn]
    · nlinarith [hF2, hqn, hqnn]
  have e3 : |q*r/(2*cr)| ≤ (n:ℝ) := by
    have hqrn : 0 ≤ q*r/(2*cr) := by positivity
    rw [abs_of_nonneg hqrn]
    have hr2 : r/(2*cr) ≤ 1/2 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 2*cr)]
      nlinarith [hrlt, hcrpos]
    have hrew : q*r/(2*cr) = q*(r/(2*cr)) := by ring
    rw [hrew]
    have hstep : q*(r/(2*cr)) ≤ q*(1/2) := mul_le_mul_of_nonneg_left hr2 hqnn
    linarith [hstep, hqn, hqnn]
  have e4 : |r^2/(4*cr^2)| ≤ 1/4 := by
    have hnn : 0 ≤ r^2/(4*cr^2) := by positivity
    rw [abs_of_nonneg hnn]
    have hlt : r/cr < 1 := by rw [div_lt_one hcrpos]; exact hrlt
    have hrnc : 0 ≤ r/cr := div_nonneg hrnn (le_of_lt hcrpos)
    have hrew : r^2/(4*cr^2) = (r/cr)^2/4 := by field_simp
    rw [hrew]
    nlinarith [hlt, hrnc]
  have ht1 : |(-(r*(D:ℝ)/cr) + (q^2/4 - F) + (q*r/(2*cr))) + (r^2/(4*cr^2))| ≤ |-(r*(D:ℝ)/cr) + (q^2/4 - F) + (q*r/(2*cr))| + |r^2/(4*cr^2)| := abs_add_le _ _
  have ht2 : |(-(r*(D:ℝ)/cr) + (q^2/4 - F)) + (q*r/(2*cr))| ≤ |-(r*(D:ℝ)/cr) + (q^2/4 - F)| + |q*r/(2*cr)| := abs_add_le _ _
  have ht3 : |-(r*(D:ℝ)/cr) + (q^2/4 - F)| ≤ |-(r*(D:ℝ)/cr)| + |q^2/4 - F| := abs_add_le _ _
  linarith [ht1, ht2, ht3, e1, e2, e3, e4, hnR]

theorem op_3500_asymptotic_constant_limit_div_two_add_two_le (m : ℕ) : (m+2)/2 ≤ m+1 := by omega

theorem op_3500_asymptotic_constant_limit_AR_bound (Δ n D : ℕ) (hΔ : 4 ≤ Δ) :
    |op_3500_asymptotic_constant_limit_A ((n-D-1)%(Δ-2))| ≤ (Δ:ℝ) := by
  have hΔR : (4:ℝ) ≤ (Δ:ℝ) := by exact_mod_cast hΔ
  set k : ℕ := (n-D-1)%(Δ-2) with hk
  have hrv0 : (0:ℝ) ≤ (k:ℝ) := by positivity
  have hrvlt : (k:ℝ) < (Δ:ℝ)-2 := by
    have hklt : k < Δ-2 := by rw [hk]; exact Nat.mod_lt _ (show 0 < Δ-2 by omega)
    have h2 : k + 2 < Δ := by omega
    have hcast : (k:ℝ) + 2 < (Δ:ℝ) := by exact_mod_cast h2
    linarith
  have hinv : 1/((k:ℝ) + 2) ≤ 1/2 := by
    have h2 : (0:ℝ) < (k:ℝ) + 2 := by linarith
    rw [div_le_iff₀ h2]; nlinarith
  have hinvnn : (0:ℝ) ≤ 1/((k:ℝ) + 2) := by apply div_nonneg zero_le_one; linarith
  simp only [op_3500_asymptotic_constant_limit_A]
  rw [abs_le]; constructor <;> nlinarith [hrv0, hrvlt, hinv, hinvnn, hΔR]

theorem op_3500_asymptotic_constant_limit_T4_bound (Δ n D : ℕ) (hΔ : 4 ≤ Δ) (hD1 : D + 1 ≤ n) :
    |(D:ℝ) - ((((n-D-1)/(Δ-2)+2)/2 : ℕ):ℝ)| ≤ 3*(n:ℝ) := by
  set g : ℕ := ((n-D-1)/(Δ-2)+2)/2 with hg
  have hnR : (1:ℝ) ≤ (n:ℝ) := by
    have h : 1 ≤ n := by omega
    exact_mod_cast h
  have hDle : (D:ℝ) ≤ (n:ℝ) := by
    have h : D ≤ n := by omega
    exact_mod_cast h
  have hDnn : (0:ℝ) ≤ (D:ℝ) := by positivity
  have hgle : (g:ℝ) ≤ (n:ℝ) + 1 := by
    rw [hg]
    have hstep : ((n-D-1)/(Δ-2)+2)/2 ≤ (n-D-1)/(Δ-2) + 1 := op_3500_asymptotic_constant_limit_div_two_add_two_le _
    have h1 : (n-D-1)/(Δ-2) ≤ n := le_trans (Nat.div_le_self _ _) (by omega)
    have hkey : ((n-D-1)/(Δ-2)+2)/2 ≤ n + 1 := le_trans hstep (Nat.add_le_add_right h1 1)
    have hc : ((((n-D-1)/(Δ-2)+2)/2 : ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hkey
    push_cast at hc
    exact hc
  have hgnn : (0:ℝ) ≤ (g:ℝ) := by positivity
  rw [abs_le]; constructor <;> nlinarith [hgle, hDle, hnR, hgnn, hDnn]

theorem op_3500_asymptotic_constant_limit_T1_bound (n D : ℕ) (hn : 1 ≤ n) (hD : D ≤ n) :
    |(12*(D:ℝ) + ((D % 2 : ℕ):ℝ))/8| ≤ 2*(n:ℝ) := by
  set d2 : ℕ := D % 2 with hd2
  have hDle : (D:ℝ) ≤ (n:ℝ) := by exact_mod_cast hD
  have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hmod2 : (d2:ℝ) ≤ 1 := by
    rw [hd2]
    have hlt : D % 2 < 2 := Nat.mod_lt D (show 0 < 2 by norm_num)
    have h' : D % 2 ≤ 1 := by omega
    exact_mod_cast h'
  have hbase : (0:ℝ) ≤ 12*(D:ℝ) + (d2:ℝ) := by
    have hA : (0:ℝ) ≤ (D:ℝ) := by positivity
    have hB : (0:ℝ) ≤ (d2:ℝ) := by positivity
    linarith
  rw [abs_of_nonneg (div_nonneg hbase (by norm_num))]
  nlinarith [hDle, hmod2, hnR]

theorem op_3500_asymptotic_constant_limit_phi_error_bound (Δ : ℕ) (hΔ : 4 ≤ Δ) (n D : ℕ) (hn : 1 ≤ n) (hD1 : D + 1 ≤ n) :
    |((canonical_caterpillar_candidate_formula n Δ D : ℚ) : ℝ)
       - op_3500_asymptotic_constant_limit_Phi Δ n D| ≤ (50 * (Δ:ℝ) + 50) * n := by
  have hΔR : (4:ℝ) ≤ (Δ:ℝ) := by exact_mod_cast hΔ
  have hnR : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hDn : D ≤ n := by omega
  rw [op_3500_asymptotic_constant_limit_phi_sub_Phi_eq Δ n D hΔ hD1]
  set q : ℝ := (((n - D - 1)/(Δ-2) : ℕ):ℝ) with hq
  set F : ℝ := ((((n-D-1)/(Δ-2)+1)^2/4 : ℕ):ℝ) with hF
  set K : ℝ := ((n-D-1:ℕ):ℝ) with hK
  set cr : ℝ := ((Δ:ℝ)-2) with hcr
  set AR : ℝ := op_3500_asymptotic_constant_limit_A ((n-D-1) % (Δ-2)) with hAR
  set T1 : ℝ := (12*(D:ℝ) + ((D % 2 : ℕ):ℝ))/8 with hT1
  set T2 : ℝ := (K - ((n:ℝ) - (D:ℝ))) with hT2
  set B : ℝ := (q*(D:ℝ) - F - (K/cr*(D:ℝ) - K^2/(4*cr^2))) with hB
  set T4 : ℝ := ((D:ℝ) - ((((n-D-1)/(Δ-2)+2)/2 : ℕ)):ℝ) with hT4
  have hT1b : |T1| ≤ 2*(n:ℝ) := by rw [hT1]; exact op_3500_asymptotic_constant_limit_T1_bound n D hn hDn
  have hT2b : |T2| ≤ 1 := by
    rw [hT2, hK, op_3500_asymptotic_constant_limit_KR_cast n D hD1]
    have : (n:ℝ) - (D:ℝ) - 1 - ((n:ℝ)-(D:ℝ)) = -1 := by ring
    rw [this]; norm_num
  have hBb : |B| ≤ 5*(n:ℝ) := by rw [hB, hq, hF, hK, hcr]; exact op_3500_asymptotic_constant_limit_B_bound Δ n D hΔ hn hD1
  have hARb : |AR| ≤ (Δ:ℝ) := by rw [hAR]; exact op_3500_asymptotic_constant_limit_AR_bound Δ n D hΔ
  have hT4b : |T4| ≤ 3*(n:ℝ) := by rw [hT4]; exact op_3500_asymptotic_constant_limit_T4_bound Δ n D hΔ hD1
  have hAcb : |op_3500_asymptotic_constant_limit_Ac Δ| ≤ (Δ:ℝ) := by
    have hΔpos : (0:ℝ) < (Δ:ℝ) := by linarith
    have hhalf : (1:ℝ)/(Δ:ℝ) ≤ 1/2 := by rw [div_le_iff₀ hΔpos]; nlinarith
    have hhalfnn : (0:ℝ) ≤ 1/(Δ:ℝ) := by apply div_nonneg zero_le_one; positivity
    unfold op_3500_asymptotic_constant_limit_Ac
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith
  have hAcB : |op_3500_asymptotic_constant_limit_Ac Δ * B| ≤ 5*(Δ:ℝ)*(n:ℝ) := by
    rw [abs_mul]
    have h := mul_le_mul hAcb hBb (abs_nonneg _) (by linarith [hΔR])
    nlinarith [h]
  have hART4 : |AR * T4| ≤ 3*(Δ:ℝ)*(n:ℝ) := by
    rw [abs_mul]
    have h := mul_le_mul hARb hT4b (abs_nonneg _) (by linarith [hΔR])
    nlinarith [h]
  have ht1 := abs_add_le (T1+T2+ op_3500_asymptotic_constant_limit_Ac Δ * B) (AR*T4)
  have ht2 := abs_add_le (T1+T2) (op_3500_asymptotic_constant_limit_Ac Δ * B)
  have ht3 := abs_add_le T1 T2
  nlinarith [ht1, ht2, ht3, hT1b, hT2b, hAcB, hART4, hΔR, hnR]

theorem op_3500_asymptotic_constant_limit_Phi_quad (Δ : ℕ) (hΔ : 4 ≤ Δ) (n D : ℕ) :
    op_3500_asymptotic_constant_limit_Phi Δ n D =
      - op_3500_asymptotic_constant_limit_kappa Δ * (D : ℝ) ^ 2 +
        (op_3500_asymptotic_constant_limit_lam Δ * ((n : ℝ) - 1) - 1) * (D : ℝ) +
        ((n : ℝ) - op_3500_asymptotic_constant_limit_Ac Δ * ((n : ℝ) - 1) ^ 2 /
          (4 * ((Δ : ℝ) - 2) ^ 2)) := by
  have hΔ' : (4:ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hc : (Δ : ℝ) - 2 ≠ 0 := by linarith
  have hD : (Δ:ℝ) ≠ 0 := by linarith
  simp only [op_3500_asymptotic_constant_limit_Phi, op_3500_asymptotic_constant_limit_Ac,
    op_3500_asymptotic_constant_limit_kappa, op_3500_asymptotic_constant_limit_lam]
  field_simp
  ring

theorem op_3500_asymptotic_constant_limit_Phi_diff (Δ : ℕ) (hΔ : 4 ≤ Δ) (n D D' : ℕ) :
    op_3500_asymptotic_constant_limit_Phi Δ n D - op_3500_asymptotic_constant_limit_Phi Δ n D' =
      - op_3500_asymptotic_constant_limit_kappa Δ * ((D:ℝ) - op_3500_asymptotic_constant_limit_Dstar Δ n)^2
      + op_3500_asymptotic_constant_limit_kappa Δ * ((D':ℝ) - op_3500_asymptotic_constant_limit_Dstar Δ n)^2 := by
  have hk : op_3500_asymptotic_constant_limit_kappa Δ ≠ 0 := ne_of_gt (op_3500_asymptotic_constant_limit_kappa_pos Δ hΔ)
  rw [op_3500_asymptotic_constant_limit_Phi_quad Δ hΔ n D, op_3500_asymptotic_constant_limit_Phi_quad Δ hΔ n D']
  unfold op_3500_asymptotic_constant_limit_Dstar
  field_simp
  ring

theorem op_3500_asymptotic_constant_limit_x0_upper (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    op_3500_asymptotic_constant_limit_x0 Δ < 1 := by
  have hΔR : (4:ℝ) ≤ (Δ:ℝ) := by exact_mod_cast hΔ
  have hB : (0:ℝ) < ((Δ:ℝ)-1)*(5*(Δ:ℝ)-7) := by nlinarith
  unfold op_3500_asymptotic_constant_limit_x0
  rw [div_lt_one hB]; nlinarith

theorem op_3500_asymptotic_constant_limit_x0_lower (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    (1:ℝ)/((Δ:ℝ)-1) < op_3500_asymptotic_constant_limit_x0 Δ := by
  have hΔR : (4:ℝ) ≤ (Δ:ℝ) := by exact_mod_cast hΔ
  have h1pos : (0:ℝ) < (Δ:ℝ)-1 := by linarith
  have h1ne : (Δ:ℝ)-1 ≠ 0 := ne_of_gt h1pos
  have hB : (0:ℝ) < ((Δ:ℝ)-1)*(5*(Δ:ℝ)-7) := by nlinarith
  have key : (1/((Δ:ℝ)-1)) * (((Δ:ℝ)-1)*(5*(Δ:ℝ)-7)) = 5*(Δ:ℝ)-7 := by field_simp
  unfold op_3500_asymptotic_constant_limit_x0
  rw [lt_div_iff₀ hB]; rw [key]; nlinarith

theorem op_3500_asymptotic_constant_limit_x0_pos (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    0 < op_3500_asymptotic_constant_limit_x0 Δ := by
  have hΔR : (4:ℝ) ≤ (Δ:ℝ) := by exact_mod_cast hΔ
  have := op_3500_asymptotic_constant_limit_x0_lower Δ hΔ
  have h2 : (0:ℝ) < (1:ℝ)/((Δ:ℝ)-1) := by apply div_pos zero_lt_one; linarith
  linarith

theorem op_3500_asymptotic_constant_limit_feasible_witness (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∃ D' : ℕ,
      D' ∈ canonical_caterpillar_feasible_diams n Δ ∧
      |(D':ℝ) - op_3500_asymptotic_constant_limit_Dstar Δ n| ≤ 1 := by
  have hΔR : (4:ℝ) ≤ (Δ:ℝ) := by exact_mod_cast hΔ
  have h1pos : (0:ℝ) < (Δ:ℝ)-1 := by linarith
  have hΔ1cast : ((Δ-1:ℕ):ℝ) = (Δ:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ Δ)]; norm_num
  have hx0pos := op_3500_asymptotic_constant_limit_x0_pos Δ hΔ
  have hx0upper := op_3500_asymptotic_constant_limit_x0_upper Δ hΔ
  have hx0lower := op_3500_asymptotic_constant_limit_x0_lower Δ hΔ
  set δ := op_3500_asymptotic_constant_limit_x0 Δ - 1/((Δ:ℝ)-1) with hδ
  have hδpos : 0 < δ := by rw [hδ]; linarith
  set c := (op_3500_asymptotic_constant_limit_lam Δ + 1)/(2*op_3500_asymptotic_constant_limit_kappa Δ) with hc
  set K1 := c + 1 + (2*(Δ:ℝ) - 5)/((Δ:ℝ)-1) with hK1
  set K2 := (Δ:ℝ) - 1 - c with hK2
  have h1mx0 : 0 < 1 - op_3500_asymptotic_constant_limit_x0 Δ := by linarith
  obtain ⟨N1, hN1⟩ := exists_nat_gt (K1/δ)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (K2/(1 - op_3500_asymptotic_constant_limit_x0 Δ))
  obtain ⟨N3, hN3⟩ := exists_nat_gt (c/op_3500_asymptotic_constant_limit_x0 Δ)
  refine ⟨max (max N1 N2) (max N3 (max (Δ+1) 1)), ?_⟩
  intro n hn
  have hM1 : max (max N1 N2) (max N3 (max (Δ+1) 1)) ≤ n := hn
  have hMMA : max N1 N2 ≤ max (max N1 N2) (max N3 (max (Δ+1) 1)) := le_max_left _ _
  have hMMB : max N3 (max (Δ+1) 1) ≤ max (max N1 N2) (max N3 (max (Δ+1) 1)) := le_max_right _ _
  have hC : max (Δ+1) 1 ≤ max N3 (max (Δ+1) 1) := le_max_right _ _
  have hAA : N1 ≤ max N1 N2 := le_max_left _ _
  have hAB : N2 ≤ max N1 N2 := le_max_right _ _
  have hBA : N3 ≤ max N3 (max (Δ+1) 1) := le_max_left _ _
  have hBB : Δ+1 ≤ max (Δ+1) 1 := le_max_left _ _
  have hBC : 1 ≤ max (Δ+1) 1 := le_max_right _ _
  have hnN1 : N1 ≤ n := le_trans (le_trans hAA hMMA) hM1
  have hnN2 : N2 ≤ n := le_trans (le_trans hAB hMMA) hM1
  have hnN3 : N3 ≤ n := le_trans (le_trans hBA hMMB) hM1
  have hnD : Δ + 1 ≤ n := le_trans (le_trans (le_trans hBB hC) hMMB) hM1
  have hnR : (n:ℝ) ≥ (N1:ℝ) := by exact_mod_cast hnN1
  have hN1' : K1 < (N1:ℝ) * δ := (div_lt_iff₀ hδpos).mp hN1
  have hnd : (N1:ℝ) * δ ≤ (n:ℝ) * δ := by apply mul_le_mul_of_nonneg_right _ (le_of_lt hδpos); exact hnR
  have hK1lt : K1 < (n:ℝ) * δ := lt_of_lt_of_le hN1' hnd
  have hDstar_eq : op_3500_asymptotic_constant_limit_Dstar Δ n = op_3500_asymptotic_constant_limit_x0 Δ * (n:ℝ) - c := by
    rw [hc]; exact op_3500_asymptotic_constant_limit_Dstar_eq Δ hΔ n
  have hkey1 : (n:ℝ) * δ - K1 = op_3500_asymptotic_constant_limit_x0 Δ * (n:ℝ) - c - 1 - (n + 2*(Δ:ℝ) - 5)/((Δ:ℝ)-1) := by
    rw [hδ, hK1]; field_simp; ring
  have hDstar_gt : op_3500_asymptotic_constant_limit_x0 Δ * (n:ℝ) - c - 1 > (n + 2*(Δ:ℝ) - 5)/((Δ:ℝ)-1) := by
    linarith [hK1lt, hkey1]
  have hN2' : K2 < (N2:ℝ) * (1 - op_3500_asymptotic_constant_limit_x0 Δ) := (div_lt_iff₀ h1mx0).mp hN2
  have hnR2 : (n:ℝ) ≥ (N2:ℝ) := by exact_mod_cast hnN2
  have hnd2 : (N2:ℝ) * (1 - op_3500_asymptotic_constant_limit_x0 Δ) ≤ (n:ℝ) * (1 - op_3500_asymptotic_constant_limit_x0 Δ) := by
    apply mul_le_mul_of_nonneg_right _ (le_of_lt h1mx0); exact hnR2
  have hK2lt : K2 < (n:ℝ) * (1 - op_3500_asymptotic_constant_limit_x0 Δ) := lt_of_lt_of_le hN2' hnd2
  have hDstar_lt : op_3500_asymptotic_constant_limit_x0 Δ * (n:ℝ) - c < (n:ℝ) - (Δ:ℝ) + 1 := by
    nlinarith [hK2lt, hK2]
  have hN3' : c < (N3:ℝ) * op_3500_asymptotic_constant_limit_x0 Δ := (div_lt_iff₀ hx0pos).mp hN3
  have hnR3 : (n:ℝ) ≥ (N3:ℝ) := by exact_mod_cast hnN3
  have hnd3 : (N3:ℝ) * op_3500_asymptotic_constant_limit_x0 Δ ≤ (n:ℝ) * op_3500_asymptotic_constant_limit_x0 Δ := by
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hx0pos); exact hnR3
  have hcn : c < (n:ℝ) * op_3500_asymptotic_constant_limit_x0 Δ := lt_of_lt_of_le hN3' hnd3
  have hDstarnn : 0 ≤ op_3500_asymptotic_constant_limit_Dstar Δ n := by
    rw [hDstar_eq]; nlinarith
  refine ⟨Nat.floor (op_3500_asymptotic_constant_limit_Dstar Δ n), ?_, ?_⟩
  · rw [canonical_caterpillar_feasible_diams, Finset.mem_Icc]
    have hLcast : (((n + 2*Δ - 5)/(Δ-1) : ℕ) : ℝ) ≤ (n + 2*(Δ:ℝ) - 5)/((Δ:ℝ)-1) := by
      rw [show (n + 2*(Δ:ℝ) - 5)/((Δ:ℝ)-1) = ((n + 2*Δ - 5 : ℕ):ℝ)/(((Δ-1:ℕ)):ℝ) by
        have h5 : 5 ≤ n + 2*Δ := by omega
        rw [Nat.cast_sub h5, hΔ1cast]; push_cast; ring]
      exact Nat.cast_div_le
    have hLle : ((n + 2*Δ - 5)/(Δ-1) : ℕ) ≤ Nat.floor (op_3500_asymptotic_constant_limit_Dstar Δ n) := by
      apply Nat.le_floor
      rw [hDstar_eq]
      linarith [hLcast, hDstar_gt]
    have hUge : Nat.floor (op_3500_asymptotic_constant_limit_Dstar Δ n) ≤ n - Δ + 1 := by
      have hUl : Nat.floor (op_3500_asymptotic_constant_limit_Dstar Δ n) < (n - Δ + 1) := by
        rw [Nat.floor_lt hDstarnn]
        have hUcast : ((n - Δ + 1 : ℕ) : ℝ) = (n:ℝ) - (Δ:ℝ) + 1 := by
          have hle : Δ ≤ n := by omega
          rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
        rw [hUcast]; rw [hDstar_eq]; exact hDstar_lt
      exact le_of_lt hUl
    exact ⟨hLle, hUge⟩
  · have hDle : (Nat.floor (op_3500_asymptotic_constant_limit_Dstar Δ n) : ℝ) ≤ op_3500_asymptotic_constant_limit_Dstar Δ n := Nat.floor_le hDstarnn
    have hDround : op_3500_asymptotic_constant_limit_Dstar Δ n < (Nat.floor (op_3500_asymptotic_constant_limit_Dstar Δ n) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]; constructor <;> linarith

theorem op_3500_asymptotic_constant_limit_tendsto_of_bound (Δ : ℕ) (hΔ : 4 ≤ Δ) (D : ℕ → ℕ) (K : ℝ)
    (hbound : ∀ᶠ n in Filter.atTop, ((D n:ℝ) - op_3500_asymptotic_constant_limit_Dstar Δ n)^2 ≤ K * (n:ℝ) + 1) :
    Filter.Tendsto (fun n => (D n:ℝ)/(n:ℝ)) Filter.atTop (nhds (op_3500_asymptotic_constant_limit_x0 Δ)) := by
  have h1 : Filter.Tendsto (fun n:ℕ => K/(n:ℝ)) Filter.atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat K
  have h2 : Filter.Tendsto (fun n:ℕ => 1/(n:ℝ)^2) Filter.atTop (nhds 0) := by
    have hp := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).pow 2
    simpa [div_pow, one_pow] using hp
  have hinner : Filter.Tendsto (fun n:ℕ => K/(n:ℝ) + 1/(n:ℝ)^2) Filter.atTop (nhds 0) := by
    simpa using h1.add h2
  have hsqrt : Filter.Tendsto (fun n:ℕ => Real.sqrt (K/(n:ℝ) + 1/(n:ℝ)^2)) Filter.atTop (nhds 0) := by
    have := hinner.sqrt
    simpa [Real.sqrt_zero] using this
  have hcT : Filter.Tendsto (fun n:ℕ => |(op_3500_asymptotic_constant_limit_lam Δ + 1)/(2*op_3500_asymptotic_constant_limit_kappa Δ)|/(n:ℝ)) Filter.atTop (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hg : Filter.Tendsto (fun n:ℕ => Real.sqrt (K/(n:ℝ) + 1/(n:ℝ)^2) + |(op_3500_asymptotic_constant_limit_lam Δ + 1)/(2*op_3500_asymptotic_constant_limit_kappa Δ)|/(n:ℝ)) Filter.atTop (nhds 0) := by
    simpa using hsqrt.add hcT
  have hfg : ∀ᶠ n:ℕ in Filter.atTop, |(D n:ℝ)/(n:ℝ) - op_3500_asymptotic_constant_limit_x0 Δ| ≤ Real.sqrt (K/(n:ℝ) + 1/(n:ℝ)^2) + |(op_3500_asymptotic_constant_limit_lam Δ + 1)/(2*op_3500_asymptotic_constant_limit_kappa Δ)|/(n:ℝ) := by
    filter_upwards [hbound, Filter.eventually_ge_atTop 1] with n hb hn1
    have hn1R : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn1
    have hDstareq := op_3500_asymptotic_constant_limit_Dstar_eq Δ hΔ n
    set c := (op_3500_asymptotic_constant_limit_lam Δ + 1)/(2*op_3500_asymptotic_constant_limit_kappa Δ) with hcdef
    have hxeq : op_3500_asymptotic_constant_limit_x0 Δ = op_3500_asymptotic_constant_limit_Dstar Δ n / (n:ℝ) + c/(n:ℝ) := by
      rw [hDstareq]; field_simp; ring
    have hdecomp : (D n:ℝ)/(n:ℝ) - op_3500_asymptotic_constant_limit_x0 Δ = ((D n:ℝ) - op_3500_asymptotic_constant_limit_Dstar Δ n)/(n:ℝ) - c/(n:ℝ) := by
      rw [hxeq]; field_simp; ring
    rw [hdecomp]
    have htri : |((D n:ℝ) - op_3500_asymptotic_constant_limit_Dstar Δ n)/(n:ℝ) - c/(n:ℝ)| ≤ |((D n:ℝ) - op_3500_asymptotic_constant_limit_Dstar Δ n)/(n:ℝ)| + |c/(n:ℝ)| := by
      have h := abs_add_le (((D n:ℝ) - op_3500_asymptotic_constant_limit_Dstar Δ n)/(n:ℝ)) (-(c/(n:ℝ)))
      simpa [sub_eq_add_neg, abs_neg] using h
    have hxnonneg : (0:ℝ) ≤ |(D n:ℝ) - op_3500_asymptotic_constant_limit_Dstar Δ n|/(n:ℝ) := by
      apply div_nonneg (abs_nonneg _) (le_of_lt hn1R)
    have hkey2 : (|(D n:ℝ) - op_3500_asymptotic_constant_limit_Dstar Δ n|/(n:ℝ))^2 ≤ K/(n:ℝ) + 1/(n:ℝ)^2 := by
      rw [div_pow, sq_abs, div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)^2)]
      have hmul : (K/(n:ℝ) + 1/(n:ℝ)^2) * (n:ℝ)^2 = K*(n:ℝ) + 1 := by field_simp <;> ring
      rw [hmul]; exact hb
    have hy : (0:ℝ) ≤ K/(n:ℝ) + 1/(n:ℝ)^2 := le_trans (sq_nonneg _) hkey2
    have hmain : |((D n:ℝ) - op_3500_asymptotic_constant_limit_Dstar Δ n)/(n:ℝ)| ≤ Real.sqrt (K/(n:ℝ) + 1/(n:ℝ)^2) := by
      rw [abs_div, abs_of_pos hn1R]
      exact (Real.le_sqrt hxnonneg hy).mpr hkey2
    have hcc : |c/(n:ℝ)| = |c|/(n:ℝ) := by rw [abs_div, abs_of_pos hn1R]
    rw [hcc] at htri
    linarith [htri, hmain]
  have hf0 : Filter.Tendsto (fun n:ℕ => |(D n:ℝ)/(n:ℝ) - op_3500_asymptotic_constant_limit_x0 Δ|) Filter.atTop (nhds 0) :=
    squeeze_zero' (Filter.Eventually.of_forall (fun n => abs_nonneg _)) hfg hg
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hf0

/-- Open Problem OP-3500: any sequence of maximizing diameters has asymptotic ratio c_Δ as n → ∞. -/
theorem op_3500_asymptotic_constant_limit (Δ : ℕ) (hΔ : 4 ≤ Δ) (D : ℕ → ℕ)
    (hD : ∀ n, Δ + 1 ≤ n → is_maximizing_canonical_caterpillar_diam n Δ (D n)) :
    Filter.Tendsto (fun n ↦ ((D n : ℝ)) / (n : ℝ)) Filter.atTop
      (nhds ((canonical_caterpillar_asymptotic_constant Δ : ℚ) : ℝ)) := by
  have hKpos : 0 < op_3500_asymptotic_constant_limit_kappa Δ :=
    op_3500_asymptotic_constant_limit_kappa_pos Δ hΔ
  rw [op_3500_asymptotic_constant_limit_x0_cast Δ]
  refine op_3500_asymptotic_constant_limit_tendsto_of_bound Δ hΔ D
    (2 * (50 * (Δ:ℝ) + 50) / op_3500_asymptotic_constant_limit_kappa Δ) ?_
  obtain ⟨N, hN⟩ := op_3500_asymptotic_constant_limit_feasible_witness Δ hΔ
  refine Filter.eventually_atTop.mpr ⟨max N (Δ+1), fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnD : Δ + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  obtain ⟨D', hD'mem, hD'close⟩ := hN n hnN
  have hDn := hD n hnD
  simp only [is_maximizing_canonical_caterpillar_diam] at hDn
  obtain ⟨hDnmem, hDnmax⟩ := hDn
  have hD'mem' : D' ∈ Finset.Icc ((n + 2 * Δ - 5) / (Δ - 1)) (n - Δ + 1) := hD'mem
  have hDnmem' : D n ∈ Finset.Icc ((n + 2 * Δ - 5) / (Δ - 1)) (n - Δ + 1) := hDnmem
  have hD'le : D' ≤ n - Δ + 1 := (Finset.mem_Icc.mp hD'mem').2
  have hDnle : D n ≤ n - Δ + 1 := (Finset.mem_Icc.mp hDnmem').2
  have hD'1 : D' + 1 ≤ n := by omega
  have hDn1 : D n + 1 ≤ n := by omega
  have e1 := op_3500_asymptotic_constant_limit_phi_error_bound Δ hΔ n D' hn1 hD'1
  have e2 := op_3500_asymptotic_constant_limit_phi_error_bound Δ hΔ n (D n) hn1 hDn1
  have hmax' : canonical_caterpillar_candidate_formula n Δ D' ≤
      canonical_caterpillar_candidate_formula n Δ (D n) := hDnmax D' hD'mem
  have hmax'R : ((canonical_caterpillar_candidate_formula n Δ D' : ℚ) : ℝ) ≤
      ((canonical_caterpillar_candidate_formula n Δ (D n) : ℚ) : ℝ) := by exact_mod_cast hmax'
  have hE : op_3500_asymptotic_constant_limit_Phi Δ n D' - op_3500_asymptotic_constant_limit_Phi Δ n (D n) =
      (op_3500_asymptotic_constant_limit_Phi Δ n D' - ((canonical_caterpillar_candidate_formula n Δ D' : ℚ) : ℝ))
      + (((canonical_caterpillar_candidate_formula n Δ D' : ℚ) : ℝ) - ((canonical_caterpillar_candidate_formula n Δ (D n) : ℚ) : ℝ))
      + (((canonical_caterpillar_candidate_formula n Δ (D n) : ℚ) : ℝ) - op_3500_asymptotic_constant_limit_Phi Δ n (D n)) := by
    ring
  have hPhi : op_3500_asymptotic_constant_limit_Phi Δ n D' - op_3500_asymptotic_constant_limit_Phi Δ n (D n)
      ≤ 2 * (50 * (Δ:ℝ) + 50) * (n:ℝ) := by
    have a1 := abs_le.mp e1
    have a2 := abs_le.mp e2
    rw [hE]
    linarith [a1.1, a1.2, a2.1, a2.2, hmax'R]
  have hdiff := op_3500_asymptotic_constant_limit_Phi_diff Δ hΔ n (D n) D'
  have hDsq : op_3500_asymptotic_constant_limit_kappa Δ * ((D':ℝ) - op_3500_asymptotic_constant_limit_Dstar Δ n)^2
      ≤ op_3500_asymptotic_constant_limit_kappa Δ := by
    have h1 := abs_le.mp hD'close
    have hsq1 : ((D':ℝ) - op_3500_asymptotic_constant_limit_Dstar Δ n)^2 ≤ 1 := by
      nlinarith [h1.1, h1.2]
    nlinarith [hsq1, hKpos]
  have hkey : op_3500_asymptotic_constant_limit_kappa Δ * ((D n:ℝ) - op_3500_asymptotic_constant_limit_Dstar Δ n)^2
      ≤ 2 * (50 * (Δ:ℝ) + 50) * (n:ℝ) + op_3500_asymptotic_constant_limit_kappa Δ := by
    linarith [hdiff, hPhi, hDsq]
  have hmul : ((2 * (50 * (Δ:ℝ) + 50) / op_3500_asymptotic_constant_limit_kappa Δ) * (n:ℝ) + 1)
      * op_3500_asymptotic_constant_limit_kappa Δ
      = 2 * (50 * (Δ:ℝ) + 50) * (n:ℝ) + op_3500_asymptotic_constant_limit_kappa Δ := by
    field_simp
  nlinarith [hkey, hmul, hKpos]
