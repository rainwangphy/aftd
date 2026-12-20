import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedSignedCanonical
import AFTD.Kb.Tcs.BidirectedK4Src
import AFTD.Kb.Tcs.BidirectedK4Tgt
import AFTD.Kb.Tcs.BidirectedHasNzIntegerFlow
import AFTD.Kb.Tcs.BidirectedHasZeroMeanCongruentSixFlows
import AFTD.Kb.Tcs.BidirectedIncidence
import AFTD.Kb.Tcs.BidirectedMultigraph

/-!
# bidirected_k4_normalized_dichotomy

Topic: graphs   Node: 4038e770a0a3

Provenance: helper lemma. step towards signed_cubic_zero_mean_congruent_six_flows_of_card_lt_eight

For every signing of the canonical K4 whose edges 0,1,2 (those at vertex 0) are positive, either a family of zero-mean congruent six-flows exists, or there is no nowhere-zero integer flow at all.
-/

open Finset
namespace TinySix
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n m : ℕ}
lemma cert (G : BidirectedMultigraph (Fin n) (Fin m)) (g : Fin 6 → Fin m → ℤ)
    (h : (∀ i v, ∑ e, bidirected_incidence G e v * g i e = 0) ∧
      (∀ i e, 1 ≤ |g i e| ∧ |g i e| ≤ 5) ∧
      (∀ i e, (6 : ℤ) ∣ g i e - g 0 e) ∧
      (∀ e, ∑ i, g i e = 0)) :
    bidirected_has_zero_mean_congruent_six_flows G :=
  ⟨6, by decide, g, h⟩
lemma ban (G : BidirectedMultigraph (Fin n) (Fin m)) (w : Fin n → ℤ) (j : Fin m)
    (h : ∀ e, ∑ v, w v * bidirected_incidence G e v = if j = e then (2:ℤ) else 0) :
    ¬ bidirected_has_nz_integer_flow G := by
  rintro ⟨f,hf,hn⟩
  have v : ∑ e, (∑ i, w i * bidirected_incidence G e i) * f e = 0 := by
    simp only [Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,hf,mul_zero,Finset.sum_const_zero]
  simp [h,ite_mul] at v
  exact hn _ v
end TinySix
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

/-- K4 dichotomy after switching normalization: witness or no flow at all. -/
theorem bidirected_k4_normalized_dichotomy (s : Fin 6 → ℤ)
    (hs : ∀ e, s e = 1 ∨ s e = -1) (h0 : s 0 = 1) (h1 : s 1 = 1) (h2 : s 2 = 1) :
    bidirected_has_zero_mean_congruent_six_flows
        (bidirected_signed_canonical bidirected_k4_src bidirected_k4_tgt s hs) ∨
      ¬ bidirected_has_nz_integer_flow
        (bidirected_signed_canonical bidirected_k4_src bidirected_k4_tgt s hs) := by
  obtain h3|h3 := hs 3 <;>
    obtain h4|h4 := hs 4 <;>
    obtain h5|h5 := hs 5
  all_goals
    have es : s = ![s 0, s 1, s 2, s 3, s 4, s 5] := by funext i; fin_cases i <;> rfl
    rw [h0, h1, h2, h3, h4, h5] at es
    subst s
  · left
    exact TinySix.cert (bidirected_signed_canonical bidirected_k4_src bidirected_k4_tgt ![1, 1, 1, 1, 1, 1] (by decide)) ![![-5, 1, 4, 4, 1, -5], ![1, -5, 4, 4, -5, 1], ![1, 1, -2, -2, 1, 1], ![1, 1, -2, -2, 1, 1], ![1, 1, -2, -2, 1, 1], ![1, 1, -2, -2, 1, 1]] (by decide +kernel)
  · right
    exact TinySix.ban (bidirected_signed_canonical bidirected_k4_src bidirected_k4_tgt ![1, 1, 1, 1, 1, -1] (by decide)) ![1, 1, -1, -1] 0 (by decide +kernel)
  · right
    exact TinySix.ban (bidirected_signed_canonical bidirected_k4_src bidirected_k4_tgt ![1, 1, 1, 1, -1, 1] (by decide)) ![1, -1, 1, -1] 1 (by decide +kernel)
  · right
    exact TinySix.ban (bidirected_signed_canonical bidirected_k4_src bidirected_k4_tgt ![1, 1, 1, 1, -1, -1] (by decide)) ![-1, 1, 1, 1] 3 (by decide +kernel)
  · right
    exact TinySix.ban (bidirected_signed_canonical bidirected_k4_src bidirected_k4_tgt ![1, 1, 1, -1, 1, 1] (by decide)) ![1, -1, -1, 1] 2 (by decide +kernel)
  · right
    exact TinySix.ban (bidirected_signed_canonical bidirected_k4_src bidirected_k4_tgt ![1, 1, 1, -1, 1, -1] (by decide)) ![-1, 1, 1, 1] 4 (by decide +kernel)
  · right
    exact TinySix.ban (bidirected_signed_canonical bidirected_k4_src bidirected_k4_tgt ![1, 1, 1, -1, -1, 1] (by decide)) ![-1, 1, 1, 1] 5 (by decide +kernel)
  · left
    exact TinySix.cert (bidirected_signed_canonical bidirected_k4_src bidirected_k4_tgt ![1, 1, 1, -1, -1, -1] (by decide)) ![![-5, 2, 3, 4, 1, 2], ![1, -4, 3, -2, 1, 2], ![1, -4, 3, -2, 1, 2], ![1, 2, -3, -2, 1, -4], ![1, 2, -3, 4, -5, 2], ![1, 2, -3, -2, 1, -4]] (by decide +kernel)
