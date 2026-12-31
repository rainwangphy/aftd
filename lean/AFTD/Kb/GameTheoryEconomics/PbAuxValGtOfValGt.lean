import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PbBundleVal
import AFTD.Kb.GameTheoryEconomics.PbAuxVal
import AFTD.Kb.GameTheoryEconomics.PbLowCount
import AFTD.Kb.GameTheoryEconomics.PbAuxValGeOfValGe

/-!
# pb_aux_val_gt_of_val_gt

Topic: fair_division   Node: f46c68ba73f8

Provenance: formalization of a published result. Source: arXiv:2612.48002 Lemma 2

For n agents Fin n and a finite goods type G with decidable equality, let v : Fin n → G → ℝ be a bivalued valuation profile with ratios r : Fin n → ℝ (where 1 < r i and v i g = 1 ∨ v i g = r i for all i, g), let X : Fin n → Finset G be an allocation, and let p : Fin n → ℝ satisfy 1 ≤ p i ≤ r i and condition (2) that p i < r i implies (pb_low_count v r X i : ℝ) < p i for all i. If agent i : Fin n strictly prefers a bundle B : Finset G to X i under v i (pb_bundle_val (v i) (X i) < pb_bundle_val (v i) B), then agent i also strictly prefers B to X i under the auxiliary valuation pb_aux_val v r p i (pb_bundle_val (pb_aux_val v r p i) (X i) < pb_bundle_val (pb_aux_val v r p i) B).
-/

open Classical in
/-- Lemma 2 (strict comparison): Under condition (2), if v_i(B) > v_i(X_i) then w_i(B) > w_i(X_i). -/
theorem pb_aux_val_gt_of_val_gt
    (n : ℕ) {G : Type*} [DecidableEq G] [Fintype G]
    (v : Fin n → G → ℝ) (r : Fin n → ℝ) (hr : ∀ i, 1 < r i)
    (hv : ∀ i g, v i g = 1 ∨ v i g = r i)
    (X : Fin n → Finset G) (p : Fin n → ℝ) (hp : ∀ i, 1 ≤ p i ∧ p i ≤ r i)
    (h2 : ∀ i, p i < r i → (pb_low_count v r X i : ℝ) < p i)
    (i : Fin n) (B : Finset G)
    (hB : pb_bundle_val (v i) (X i) < pb_bundle_val (v i) B) :
    pb_bundle_val (pb_aux_val v r p i) (X i) < pb_bundle_val (pb_aux_val v r p i) B := by
  rw [pb_aux_val_ge_of_val_ge_aux_bundle_val_decomp v r p i (X i)]
  rw [pb_aux_val_ge_of_val_ge_aux_bundle_val_decomp v r p i B]
  have hB' : ({g ∈ X i | v i g = r i}.card : ℝ) * r i + ({g ∈ X i | v i g ≠ r i}.card : ℝ) <
      ({g ∈ B | v i g = r i}.card : ℝ) * r i + ({g ∈ B | v i g ≠ r i}.card : ℝ) := by
    have hX := pb_aux_val_ge_of_val_ge_bundle_val_decomp v r hv i (X i)
    have hB_val := pb_aux_val_ge_of_val_ge_bundle_val_decomp v r hv i B
    linarith
  set q := {g ∈ X i | v i g = r i}.card
  set e := {g ∈ X i | v i g ≠ r i}.card
  set u := {g ∈ B | v i g = r i}.card
  set s := {g ∈ B | v i g ≠ r i}.card
  rcases le_or_gt u q with huq | hqu
  · have : ((u : ℝ) * p i + s) - ((q : ℝ) * p i + e) =
        ((u : ℝ) * r i + s - ((q : ℝ) * r i + e)) + ((q : ℝ) - (u : ℝ)) * (r i - p i) := by ring
    rw [← sub_pos, this]
    have h1 : 0 < (u : ℝ) * r i + s - ((q : ℝ) * r i + e) := by linarith
    have h2' : 0 ≤ ((q : ℝ) - (u : ℝ)) * (r i - p i) := by
      apply mul_nonneg
      · exact sub_nonneg.mpr (Nat.cast_le.mpr huq)
      · linarith [(hp i).2]
    linarith
  · rcases eq_or_lt_of_le (hp i).2 with hpeq | hplt
    · rw [hpeq]
      exact hB'
    · have he_lt : (e : ℝ) < p i := by
        have := h2 i hplt
        dsimp [pb_low_count] at this
        exact this
      have hu_ge : (q : ℝ) + 1 ≤ (u : ℝ) := by
        exact_mod_cast hqu
      have hp1 : 1 ≤ p i := (hp i).1
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      have hmul : (q : ℝ) * p i + p i ≤ (u : ℝ) * p i := by
        have := mul_le_mul_of_nonneg_right hu_ge (by linarith : 0 ≤ p i)
        ring_nf at this ⊢
        exact this
      linarith
