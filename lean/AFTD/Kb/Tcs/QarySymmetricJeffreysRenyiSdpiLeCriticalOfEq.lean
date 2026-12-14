import AFTD.Prelude
import AFTD.Kb.Tcs.JeffreysRenyiSdpi
import AFTD.Kb.Tcs.QarySymmetricCriticalOrder
import AFTD.Kb.Tcs.QarySymmetricSdpiLowerOfBounded

/-!
# qary_symmetric_jeffreys_renyi_sdpi_le_critical_of_eq

Topic: information   Node: 33cf0adc5b75

Provenance: helper lemma. step towards op_3413_qary_symmetric_jeffreys_renyi_critical_order

For every natural number q ≥ 3, real transition probabilities v > 0 and u > 0 with u ≠ v and v + (q - 1 : ℝ) * u = 1, and order ρ > 0 with ρ ≠ 1, if jeffreys_renyi_sdpi q v u ρ = (v - u)^2 / (v + u) then ρ ≤ qary_symmetric_critical_order q v u.
-/

/-- For q ≥ 3 and order ρ > 0 with ρ ≠ 1, if the Jeffreys-Rényi SDPI coefficient equals (v - u)^2 / (v + u), then ρ ≤ ρ_c. -/
theorem qary_symmetric_jeffreys_renyi_sdpi_le_critical_of_eq
    (q : ℕ) (hq : 3 ≤ q) (v u : ℝ) (hv : 0 < v) (hu : 0 < u) (hne : u ≠ v)
    (hsum : v + (q - 1 : ℝ) * u = 1) (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_ne : ρ ≠ 1)
    (heq : jeffreys_renyi_sdpi q v u ρ = (v - u) ^ 2 / (v + u)) :
    ρ ≤ qary_symmetric_critical_order q v u := by
  have q3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  have q2 : 0 < (q:ℝ)-2 := by linarith
  have h := add_pos hv hu
  let D := 8*v+3*((q:ℝ)-2)*(v-u)^2
  have dp : 0 < D := by unfold D; positivity
  have t : 0 < 16*v/D := by positivity
  have r : 0 ≤ 1+16*v/D := by positivity
  have z := Real.sq_sqrt r
  have m := Real.sqrt_nonneg (1+16*v/D)
  change ρ ≤ 1/2*(1+Real.sqrt (1+16*v/D))
  rcases lt_or_gt_of_ne hρ_ne with a|a
  · nlinarith
  change sSup (PowerLift.quotients q v u ρ) = _ at heq
  have bd : BddAbove (PowerLift.quotients q v u ρ) := by
    by_contra nb
    rw [Real.sSup_of_not_bddAbove nb] at heq
    exact (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)) h).ne heq
  have e := PowerLift.fromBound hq hv hu hne hsum a
    (c:=(v-u)^2/(v+u)) (fun _ hz => (le_csSup bd hz).trans_eq heq)
  have g := e.2 (by rw [div_pow,sq_abs]; field_simp)
  let K := (2*ρ-1)^2-1
  change 3*(1-(v+u))*K*(|v-u|/(v+u))^2 ≤ _ at g
  rw [div_pow,sq_abs,show 1-(v+u)=((q:ℝ)-2)*u by linarith,
      show 3-(2*ρ-1)^2=2-K by unfold K; ring] at g
  field_simp at g
  have F : K*D ≤ 16*v := by
    apply le_of_mul_le_mul_right _ hu
    unfold D
    linarith only [g]
  have l := (le_div_iff₀ dp).mpr F
  unfold K at l
  nlinarith
