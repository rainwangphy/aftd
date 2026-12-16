import AFTD.Prelude
import AFTD.Kb.Physics.PerfectCradleLargeCapSharpRate
import AFTD.Kb.Physics.PerfectCradleContrastExponentLower
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SpringChainContrast

/-!
# perfect_cradle_uniform_contrast_iff_gap_three

Topic: classical_mechanics   Node: b16dc4850e50

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Specialize at three in one direction. In the reverse direction enlarge the constant to 10¹⁶⁰ max(U,4), reuse the same chain at all smaller admissible caps, and apply the large-cap theorem above them. Use the previously proved lower bound for the exponent.

The conjunction in OP-3551 of an upper contrast bound 1+C/D with one real C over all n≥1 and odd D≥3 and the failure of every analogous bound with positive C and exponent α>1 is equivalent to the existence of a real U such that every n≥1 admits a chain at cap 3 with contrast ≤U.
-/

open Finset
set_option maxHeartbeats 1400000

theorem perfect_cradle_uniform_contrast_iff_gap_three :
    ((∃ C : ℝ, ∀ n D : ℕ, 1 ≤ n → Odd D → 3 ≤ D →
      ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ), is_odd_gap_symmetric_spring_chain n D m k ∧
        spring_chain_contrast m k ≤ 1 + C / (D : ℝ)) ∧
    (∀ α : ℝ, 1 < α → ∀ C' : ℝ, 0 < C' → ∃ n D : ℕ, 1 ≤ n ∧ Odd D ∧ 3 ≤ D ∧
      ∀ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ), is_odd_gap_symmetric_spring_chain n D m k →
        1 + C' / (D : ℝ) ^ α < spring_chain_contrast m k)) ↔
    ∃ U : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ), is_odd_gap_symmetric_spring_chain n 3 m k ∧
        spring_chain_contrast m k ≤ U := by
  constructor
  · rintro ⟨⟨C,h⟩,_⟩
    refine ⟨1+C/(3:ℝ),fun n hn => ?_⟩
    simpa using h n 3 hn (by decide) le_rfl
  rintro ⟨U,h⟩
  let V := max U 4
  have uv : U ≤ V := le_max_left _ _
  have fv : 4 ≤ V := le_max_right _ _
  have pv : 0 ≤ V := by linarith only [fv]
  refine ⟨⟨V*10^160,?_⟩,perfect_cradle_contrast_exponent_lower⟩
  intro n D hn odd hd
  have pd : 0 < (D:ℝ) := by exact_mod_cast (show 0<D by omega)
  by_cases a : 10^160 ≤ D
  · obtain ⟨m,k,c,r⟩ := perfect_cradle_large_cap_sharp_rate hn a odd
    exact ⟨m,k,c,r.trans (add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right fv (by positivity)) pd.le) 1)⟩
  have sd : (D:ℝ) ≤ 10^160 := by exact_mod_cast (le_of_not_ge a)
  have d : V ≤ V*10^160/(D:ℝ) :=
    (le_div_iff₀ pd).mpr (mul_le_mul_of_nonneg_left sd pv)
  obtain ⟨m,k,⟨pm,pk,mm,kk,ω,z,e,g⟩,r⟩ := h n hn
  refine ⟨m,k,⟨pm,pk,mm,kk,ω,z,e,?_⟩,r.trans (uv.trans (d.trans ?_))⟩
  · intro j
    obtain ⟨t,o,l,a⟩ := g j
    exact ⟨t,o,l.trans hd,a⟩
  exact le_add_of_nonneg_left zero_le_one
