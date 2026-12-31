import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PbBundleVal
import AFTD.Kb.GameTheoryEconomics.PbAuxVal
import AFTD.Kb.GameTheoryEconomics.PbLowCount

/-!
# pb_aux_val_ge_of_val_ge

Topic: fair_division   Node: 57ca2693abff

Provenance: formalization of a published result. Source: arXiv:2612.48002 Lemma 2

For n agents Fin n and a finite goods type G with decidable equality, let v : Fin n → G → ℝ be a bivalued valuation profile with ratios r : Fin n → ℝ (where 1 < r i and v i g = 1 ∨ v i g = r i for all i, g), let X : Fin n → Finset G be an allocation, and let p : Fin n → ℝ satisfy 1 ≤ p i ≤ r i and condition (2) that p i < r i implies (pb_low_count v r X i : ℝ) < p i for all i. If agent i : Fin n weakly prefers a bundle B : Finset G to X i under v i (pb_bundle_val (v i) (X i) ≤ pb_bundle_val (v i) B), then agent i also weakly prefers B to X i under the auxiliary valuation pb_aux_val v r p i (pb_bundle_val (pb_aux_val v r p i) (X i) ≤ pb_bundle_val (pb_aux_val v r p i) B).
-/

lemma pb_aux_val_ge_of_val_ge_bundle_val_decomp {n : ℕ} {G : Type*} [DecidableEq G]
    (v : Fin n → G → ℝ) (r : Fin n → ℝ)
    (hv : ∀ i g, v i g = 1 ∨ v i g = r i)
    (i : Fin n) (S : Finset G) :
    pb_bundle_val (v i) S =
      ({g ∈ S | v i g = r i}.card : ℝ) * r i + ({g ∈ S | v i g ≠ r i}.card : ℝ) := by
  dsimp [pb_bundle_val]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun g => v i g = r i)]
  have h1 : ∑ g ∈ Finset.filter (fun g => v i g = r i) S, v i g =
      ({g ∈ S | v i g = r i}.card : ℝ) * r i := by
    rw [Finset.sum_congr rfl (fun g hg => (Finset.mem_filter.mp hg).2)]
    rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ g ∈ Finset.filter (fun g => ¬(v i g = r i)) S, v i g =
      ({g ∈ S | v i g ≠ r i}.card : ℝ) := by
    have : ∑ g ∈ Finset.filter (fun g => ¬(v i g = r i)) S, v i g =
        ∑ g ∈ Finset.filter (fun g => ¬(v i g = r i)) S, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro g hg
      have := (Finset.mem_filter.mp hg).2
      cases hv i g with
      | inl h => exact h
      | inr h => contradiction
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, h2]

lemma pb_aux_val_ge_of_val_ge_aux_bundle_val_decomp {n : ℕ} {G : Type*} [DecidableEq G]
    (v : Fin n → G → ℝ) (r : Fin n → ℝ) (p : Fin n → ℝ)
    (i : Fin n) (S : Finset G) :
    pb_bundle_val (pb_aux_val v r p i) S =
      ({g ∈ S | v i g = r i}.card : ℝ) * p i + ({g ∈ S | v i g ≠ r i}.card : ℝ) := by
  dsimp [pb_bundle_val, pb_aux_val]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun g => v i g = r i)]
  have h1 : ∑ g ∈ Finset.filter (fun g => v i g = r i) S, (if v i g = r i then p i else 1) =
      ({g ∈ S | v i g = r i}.card : ℝ) * p i := by
    have : ∑ g ∈ Finset.filter (fun g => v i g = r i) S, (if v i g = r i then p i else 1) =
        ∑ g ∈ Finset.filter (fun g => v i g = r i) S, p i := by
      apply Finset.sum_congr rfl
      intro g hg
      simp [(Finset.mem_filter.mp hg).2]
    rw [this, Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ g ∈ Finset.filter (fun g => ¬(v i g = r i)) S, (if v i g = r i then p i else 1) =
      ({g ∈ S | v i g ≠ r i}.card : ℝ) := by
    have : ∑ g ∈ Finset.filter (fun g => ¬(v i g = r i)) S, (if v i g = r i then p i else 1) =
        ∑ g ∈ Finset.filter (fun g => ¬(v i g = r i)) S, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro g hg
      simp [(Finset.mem_filter.mp hg).2]
    rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, h2]

open Classical in
/-- Lemma 2 (weak comparison): Under condition (2), if v_i(B) >= v_i(X_i) then w_i(B) >= w_i(X_i). -/
theorem pb_aux_val_ge_of_val_ge
    (n : ℕ) {G : Type*} [DecidableEq G] [Fintype G]
    (v : Fin n → G → ℝ) (r : Fin n → ℝ) (hr : ∀ i, 1 < r i)
    (hv : ∀ i g, v i g = 1 ∨ v i g = r i)
    (X : Fin n → Finset G) (p : Fin n → ℝ) (hp : ∀ i, 1 ≤ p i ∧ p i ≤ r i)
    (h2 : ∀ i, p i < r i → (pb_low_count v r X i : ℝ) < p i)
    (i : Fin n) (B : Finset G)
    (hB : pb_bundle_val (v i) (X i) ≤ pb_bundle_val (v i) B) :
    pb_bundle_val (pb_aux_val v r p i) (X i) ≤ pb_bundle_val (pb_aux_val v r p i) B := by
  rw [pb_aux_val_ge_of_val_ge_aux_bundle_val_decomp v r p i (X i)]
  rw [pb_aux_val_ge_of_val_ge_aux_bundle_val_decomp v r p i B]
  have hB' : ({g ∈ X i | v i g = r i}.card : ℝ) * r i + ({g ∈ X i | v i g ≠ r i}.card : ℝ) ≤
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
    rw [← sub_nonneg, this]
    have h1 : 0 ≤ (u : ℝ) * r i + s - ((q : ℝ) * r i + e) := by linarith
    have h2' : 0 ≤ ((q : ℝ) - (u : ℝ)) * (r i - p i) := by
      apply mul_nonneg
      · exact sub_nonneg.mpr (Nat.cast_le.mpr huq)
      · linarith [(hp i).2]
    positivity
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
      have : (q : ℝ) * p i + (e : ℝ) ≤ (u : ℝ) * p i + (s : ℝ) := by
        have hmul : (q : ℝ) * p i + p i ≤ (u : ℝ) * p i := by
          have := mul_le_mul_of_nonneg_right hu_ge (by linarith : 0 ≤ p i)
          ring_nf at this ⊢
          exact this
        linarith
      exact this
