import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# condorcet_oblivious_grid_gap

Topic: social_choice   Node: 997c70f95271

Provenance: helper lemma. OP-4157, IN-2930. Step for the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md. Used for condorcet_oblivious_three_shared.

For n at least five, let Y map functions Fin 4 → Fin n to a uniform rank, as expressed by n times each fiber size equaling n⁴. Let t,δ be real with t nonnegative and 4t³ = 1. If the number of x with every x(i) strictly below Y(x) is at least (1−(t−t⁴)−δ)n⁴, then 1/n ≤ 4δ. In addition, the output has the uniform expectation for every real test function and the win indicator has expectation at least 1−(t−t⁴)−δ.
-/

open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem condorcet_oblivious_grid_gap (n : ℕ) (hn : 5 ≤ n)
    (Y : (Fin 4 → Fin n) → Fin n)
    (hY : ∀ a, n * #((univ : Finset (Fin 4 → Fin n)).filter (fun x => Y x = a)) = n ^ 4)
    (t δ : ℝ) (ht : 0 ≤ t) (hc : 4*t^3 = 1)
    (hs : (1-(t-t^4)-δ)*(n:ℝ)^4 ≤
      (#((univ : Finset (Fin 4 → Fin n)).filter (fun x => ∀ i, x i < Y x)) : ℝ)) :
    1/(n:ℝ) ≤ 4*δ ∧
    (∀ f : Fin n → ℝ, (𝔼 x, f (Y x)) = 𝔼 a, f a) ∧
    1-(t-t^4)-δ ≤ (𝔼 x, if ∀ i, x i < Y x then (1:ℝ) else 0) := by
  classical
  have hn0 : 0 < n := by omega
  have hnR : (0:ℝ) < n := by positivity
  let S := (univ : Finset (Fin 4 → Fin n)).filter (fun x => ∀ i, x i < Y x)
  have hb (a : Fin n) : #((univ : Finset (Fin 4 → Fin n)).filter
      (fun x => Y x = a)) = n^3 := by
    apply Nat.mul_left_cancel hn0
    rw [hY]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have ht1 : t < 1 := by
      by_contra! hh
      nlinarith [one_le_pow₀ hh (n:=3)]
    have hk : ⌊(n:ℝ)*t⌋₊ < n := by
      rw [Nat.floor_lt (by positivity)]
      nlinarith
    let k : Fin n := ⟨_,hk⟩
    have hkl : (k.val:ℝ) ≤ (n:ℝ)*t := Nat.floor_le (by positivity)
    have hku : (n:ℝ)*t < (k.val:ℝ)+1 := Nat.lt_floor_add_one _
    let A := (univ : Finset (Fin 4 → Fin n)).filter (fun x => k < Y x)
    let B := Fintype.piFinset (fun _ : Fin 4 => Iio k)
    have hA : #A = (n-(k.val+1))*n^3 := by
      have hm : Set.MapsTo Y ↑A ↑(Ioi k) := fun x hx => mem_Ioi.mpr (mem_filter.mp hx).2
      rw [card_eq_sum_card_fiberwise hm]
      have h (a) (ha : a ∈ Ioi k) : #(A.filter (fun x => Y x = a)) = n^3 := by
        rw [← hb a]
        congr 1
        ext x
        simp only [A, mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact mem_Ioi.mp ha, h⟩⟩
      rw [sum_const_nat h, Fin.card_Ioi]
      congr 1
      omega
    have hB : #B = k.val^4 := by simp [B, Fin.card_Iio]
    have hsub : S ⊆ A ∪ B := by
      intro x hx
      rcases lt_or_ge k (Y x) with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact mem_union_right _ (Fintype.mem_piFinset.mpr fun i =>
        mem_Iio.mpr (lt_of_lt_of_le ((mem_filter.mp hx).2 i) h))
    have hle := (card_le_card hsub).trans (card_union_le A B)
    rw [hA,hB] at hle
    have hle' : (#S:ℝ) ≤ (((n-(k.val+1) : ℕ):ℝ)) * (n:ℝ)^3 + (k.val:ℝ)^4 := by exact_mod_cast hle
    rw [Nat.cast_sub (by omega)] at hle'
    push_cast at hle'
    have hss : (1-(t-t^4)-δ)*(n:ℝ)^4 ≤ (#S:ℝ) := hs
    have hpow : (k.val:ℝ)^4 ≤ (k.val:ℝ)*((n:ℝ)*t)^3 := by
      rw [show (k.val:ℝ)^4 = (k.val:ℝ)*(k.val:ℝ)^3 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkl 3) (by positivity)
    rw [div_le_iff₀ hnR]
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^3 by positivity)
    linarith only [hle', hss, hpow, mul_lt_mul_of_pos_right hku (show 0 < (n:ℝ)^3 by positivity),
      congrArg (fun z : ℝ => z*(n:ℝ)^4*t) hc, congrArg (fun z : ℝ => z*(n:ℝ)^3*k.val) hc]
  · intro f
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    rw [← sum_fiberwise univ Y (fun x => f (Y x))]
    have H (a) : (∑ x : Fin 4 → Fin n with Y x = a, f (Y x)) = (n:ℝ)^3 * f a := by
      trans ∑ x : Fin 4 → Fin n with Y x = a, f a
      · exact sum_congr rfl (fun x hx => congrArg f (mem_filter.mp hx).2)
      rw [sum_const, hb, nsmul_eq_mul, Nat.cast_pow]
    simp_rw [H]
    rw [← mul_sum, Nat.cast_pow]
    field_simp
  · rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, le_div_iff₀ (by positivity)]
    simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] using hs
