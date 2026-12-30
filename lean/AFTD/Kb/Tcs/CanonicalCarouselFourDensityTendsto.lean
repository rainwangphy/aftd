import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselStandardCount
import AFTD.Kb.Tcs.CarouselCanonicalOddCount
import AFTD.Kb.Tcs.OddCarouselBinomialRatioTendsto
import AFTD.Kb.Tcs.CarouselCanonicalEvenStep
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.DigraphInducedCopyCount
import AFTD.Kb.Tcs.DigraphHasInducedCopy
import AFTD.Kb.Tcs.CarouselShadowRatio
import AFTD.Kb.Tcs.CarouselPoolStandard
import AFTD.Kb.Tcs.CanonicalCarouselTournament

/-!
# canonical_carousel_four_density_tendsto

Topic: combinatorics   Node: 0f795a264966

Provenance: helper lemma. step towards odd_carousel_limit_forcing

As n tends to infinity, the proportion of 4-element vertex subsets inducing the canonical 4-vertex carousel tournament in the order n canonical carousel tournament tends to 1/2.
-/

/-- The asymptotic density of the canonical 4-vertex carousel in the sequence of canonical host tournaments C_n tends to 1/2. -/
theorem canonical_carousel_four_density_tendsto :
    Filter.Tendsto (fun n : ℕ =>
      (digraph_induced_copy_count (canonical_carousel_tournament 4) (canonical_carousel_tournament n) : ℝ) /
        (n.choose 4 : ℝ)) Filter.atTop (nhds (1 / 2)) := by
  have tri : Filter.Tendsto (fun n : ℕ => (Cr.B 3 n : ℝ) / (n.choose 3 : ℝ))
      Filter.atTop (nhds (((4 : ℝ) ^ 1)⁻¹)) :=
    odd_carousel_binomial_ratio_tendsto 1 le_rfl
  have lim := tri.const_mul (2 : ℝ)
  rw [show 2 * ((4 : ℝ) ^ 1)⁻¹ = 1 / 2 by norm_num] at lim
  refine lim.congr' (Filter.eventually_atTop.2 ⟨4,fun n hn => ?_⟩)
  have ht := Cr.tourn n
  have hs := Cr.signT_skew ht
  have st := (Cr.std_whole ht).mpr ⟨Function.Embedding.refl _,fun _ _ => Iff.rfl⟩
  have ho : Odd 3 := ⟨1,rfl⟩
  have eq := st.even_eq hs ho le_rfl
  rw [st.exact_count hs ho le_rfl,Finset.card_univ,Fintype.card_fin] at eq
  have c : n.choose 4 * 4 = n.choose 3 * (n-3) := by
    simpa only [show (4 : ℕ).choose 3 = 4 by decide,show 4-3 = (1:ℕ) by decide,
      Nat.choose_one_right] using Nat.choose_mul (n := n) (show 3 ≤ 4 by decide)
  have c3 : (n.choose 3 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : 3 ≤ n)).ne'
  have c4 : (n.choose 4 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
  dsimp only
  rw [carousel_standard_count ht,← mul_div_assoc,div_eq_div_iff c3 c4]
  exact_mod_cast (show 2 * Cr.B 3 n * n.choose 4 =
      (Cr.copies (Cr.signT (canonical_carousel_tournament n)) 4 Finset.univ).card * n.choose 3 by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    calc
      _ = Cr.B 3 n * (n.choose 4 * 4) := by ring
      _ = Cr.B 3 n * (n.choose 3 * (n-3)) := by rw [c]
      _ = ((n-3) * Cr.B 3 n) * n.choose 3 := by ring
      _ = _ := by rw [← eq,mul_assoc])
