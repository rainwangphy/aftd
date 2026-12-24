import AFTD.Prelude

/-!
# condorcet_clock_common_bundle

Topic: social_choice   Node: 8ddb779dc546

Provenance: helper lemma. OP-4157, IN-2719. See state/campaigns/condorcet_four_tools/clock_screen.md.

Suppose the raw cumulative and instantaneous fast masses L,Z,R of a common group are multiplied by a fixed c between zero and one, and its terminal silent mass A is replaced by at least 1−c(1−A). If A+L is at most one, the raw price cannot decrease. Under retention no larger than before the .42 cap and quadratic readiness ceiling pass to the new group.
-/

theorem condorcet_clock_common_bundle (c L A Z R p p' A' : ℝ)
    (cl : 0 ≤ c) (ch : c ≤ 1) (ll : 0 ≤ L) (zl : 0 ≤ Z) (rl : 0 ≤ R)
    (pl : 0 ≤ p') (pp : p' ≤ p) (cap : p*L ≤ 21/50) (pre : Z ≤ L)
    (hi : A+L ≤ 1) (late : 1-c*(1-A) ≤ A')
    (ready : p*R ≤ (1-p*Z/(21/50))*(999/1000-461/1000*p*Z/(21/50))) :
    A+L ≤ A'+c*L ∧ p'*(c*L) ≤ 21/50 ∧
    p'*(c*R) ≤ (1-p'*(c*Z)/(21/50))*(999/1000-461/1000*p'*(c*Z)/(21/50)) := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · have h1 : c * L ≤ 1 * L := by nlinarith
    have h2 : p' * (c * L) ≤ p' * L := by nlinarith
    have h3 : p' * L ≤ p * L := by nlinarith
    linarith
  · have hp : 0 ≤ p := by linarith
    have h_cZ_le_Z : c * Z ≤ 1 * Z := by nlinarith
    have h_p'cZ_le_p'Z : p' * (c * Z) ≤ p' * Z := by nlinarith
    have h_p'Z_le_pZ : p' * Z ≤ p * Z := by nlinarith
    have h_pZ_le_pL : p * Z ≤ p * L := by nlinarith
    have h_pZ_le_cap : p * Z ≤ 21 / 50 := by linarith
    have h_p'cZ_le_pZ : p' * (c * Z) ≤ p * Z := by linarith

    have h_cR_le_R : c * R ≤ 1 * R := by nlinarith
    have h_p'cR_le_p'R : p' * (c * R) ≤ p' * R := by nlinarith
    have h_p'R_le_pR : p' * R ≤ p * R := by nlinarith
    have h_LHS : p' * (c * R) ≤ p * R := by linarith

    set A1 := 1 - p * Z / (21 / 50)
    set B1 := 1 - p' * (c * Z) / (21 / 50)
    set A2 := 999 / 1000 - 461 / 1000 * p * Z / (21 / 50)
    set B2 := 999 / 1000 - 461 / 1000 * p' * (c * Z) / (21 / 50)

    have hA1 : 0 ≤ A1 := by
      dsimp [A1]
      linarith
    have h1 : A1 ≤ B1 := by
      dsimp [A1, B1]
      linarith
    have hA2 : 0 ≤ A2 := by
      dsimp [A2]
      linarith
    have h2 : A2 ≤ B2 := by
      dsimp [A2, B2]
      linarith

    have h_prod : A1 * A2 ≤ B1 * B2 := by nlinarith
    linarith
