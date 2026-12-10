import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FirstPriceFloorGain
import AFTD.Kb.GameTheoryEconomics.FirstPriceWinProbAddLeOne
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.FirstPriceWinProb
import AFTD.Kb.GameTheoryEconomics.AuctionBidLeMaxBid
import AFTD.Kb.GameTheoryEconomics.AuctionArgmaxBidEqMaxBid
import AFTD.Kb.GameTheoryEconomics.AuctionMaxBid
import AFTD.Kb.GameTheoryEconomics.FirstPriceUtility
import AFTD.Kb.GameTheoryEconomics.AuctionArgmaxBid
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.AuctionEqArgmaxBidOfStrictMax

/-!
# firstPriceFloorGain_sum_ge_of_lt

Topic: mechanism_design   Node: 78e99602033d

Provenance: helper lemma. scout/2612-11418-a-square-root-revenue-shortfall-in-first-price-auctions.md:144

For any bid profile b where the shortfall x = M - Auction.maxBid b strictly exceeds q with 0 ≤ q, and top two bidders i₁ ≠ i₂ with valuations M ≤ v i₁ and v i₂ = M, the sum of gains firstPriceFloorGain v i₁ (M - q) b + firstPriceFloorGain v i₂ (M - q) b is at least 2 * q - (M - Auction.maxBid b).
-/

lemma firstPriceFloorGain_sum_ge_of_lt_bid_le_maxBid {I : Type*} [Fintype I] [Nontrivial I]
    (b : I → ℝ) (i : I) : b i ≤ Auction.maxBid b := by
  have := Auction.bid_le_maxBid b i
  rwa [Auction.argmaxBid_eq_maxBid b] at this

lemma firstPriceFloorGain_sum_ge_of_lt_winProb_eq_one_of_lt {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I]
    (b : I → ℝ) (i : I) (h : ∀ j, j ≠ i → b j < b i) :
    firstPriceWinProb b i = 1 := by
  have harg : i = Auction.argmaxBid b := Auction.eq_argmaxBid_of_strict_max b i h
  have hmax : Auction.maxBid b = b i := by rw [← Auction.argmaxBid_eq_maxBid b, ← harg]
  rw [firstPriceWinProb]
  have hbi : b i = Auction.maxBid b := hmax.symm
  rw [if_pos hbi]
  have hset : Finset.univ.filter (fun j => b j = Auction.maxBid b) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hmax]
    constructor
    · intro hj
      by_contra hne
      have := h j hne
      linarith
    · rintro rfl
      rfl
  rw [hset, Finset.card_singleton, Nat.cast_one, div_one]

lemma firstPriceFloorGain_sum_ge_of_lt_utility_eq_of_lt {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I]
    (v : I → ℝ) (b : I → ℝ) (i : I) (h : ∀ j, j ≠ i → b j < b i) :
    firstPriceUtility v b i = v i - b i := by
  rw [firstPriceUtility, firstPriceFloorGain_sum_ge_of_lt_winProb_eq_one_of_lt b i h, mul_one]

lemma firstPriceFloorGain_sum_ge_of_lt_deviate_utility {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I]
    (v : I → ℝ) (b : I → ℝ) (i : I) (r : ℝ) (hr : Auction.maxBid b < r) :
    firstPriceUtility v (Function.update b i (max (b i) r)) i = v i - r := by
  have hmax_eq : max (b i) r = r := max_eq_right (le_of_lt (lt_of_le_of_lt (firstPriceFloorGain_sum_ge_of_lt_bid_le_maxBid b i) hr))
  rw [hmax_eq]
  have hstrict : ∀ j, j ≠ i → Function.update b i r j < Function.update b i r i := by
    intro j hj
    simp only [Function.update_self]
    rw [Function.update_of_ne hj]
    exact lt_of_le_of_lt (firstPriceFloorGain_sum_ge_of_lt_bid_le_maxBid b j) hr
  have hutil := firstPriceFloorGain_sum_ge_of_lt_utility_eq_of_lt v (Function.update b i r) i hstrict
  simp only [Function.update_self] at hutil
  exact hutil

lemma firstPriceFloorGain_sum_ge_of_lt_utility_eq_maxBid {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I]
    (v : I → ℝ) (b : I → ℝ) (i : I) :
    firstPriceUtility v b i = (v i - Auction.maxBid b) * firstPriceWinProb b i := by
  rw [firstPriceUtility, firstPriceWinProb]
  split_ifs with h
  · rw [h]
  · rw [mul_zero, mul_zero]

lemma firstPriceFloorGain_sum_ge_of_lt_winProb_nonneg {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I]
    (b : I → ℝ) (i : I) : 0 ≤ firstPriceWinProb b i := by
  rw [firstPriceWinProb]
  split_ifs
  · positivity
  · rfl

/-- Sum of gains from floor deviation M - q for top two bidders is at least 2q - x when q < x = M - H(b). -/
theorem firstPriceFloorGain_sum_ge_of_lt {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I]
    (v : I → ℝ) (i₁ i₂ : I) (hne : i₁ ≠ i₂) (M : ℝ)
    (hv1 : M ≤ v i₁) (hv2 : v i₂ = M)
    (b : I → ℝ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq : q < M - Auction.maxBid b) :
    2 * q - (M - Auction.maxBid b) ≤
      firstPriceFloorGain v i₁ (M - q) b + firstPriceFloorGain v i₂ (M - q) b := by
  have hr : Auction.maxBid b < M - q := by linarith
  rw [firstPriceFloorGain, firstPriceFloorGain]
  rw [firstPriceFloorGain_sum_ge_of_lt_deviate_utility v b i₁ (M - q) hr]
  rw [firstPriceFloorGain_sum_ge_of_lt_deviate_utility v b i₂ (M - q) hr]
  rw [firstPriceFloorGain_sum_ge_of_lt_utility_eq_maxBid v b i₁]
  rw [firstPriceFloorGain_sum_ge_of_lt_utility_eq_maxBid v b i₂]
  set w1 := firstPriceWinProb b i₁
  set w2 := firstPriceWinProb b i₂
  have hw2 : 0 ≤ w2 := firstPriceFloorGain_sum_ge_of_lt_winProb_nonneg b i₂
  have hw12 : w1 + w2 ≤ 1 := firstPriceWinProb_add_le_one b i₁ i₂ hne
  have hw1_le1 : w1 ≤ 1 := by linarith
  have hpos : 0 ≤ 1 - w1 := by linarith
  have hM_H : 0 ≤ M - Auction.maxBid b := by linarith
  have h1 : q - (M - Auction.maxBid b) * w1 ≤
      (v i₁ - (M - q)) - (v i₁ - Auction.maxBid b) * w1 := by
    have : (v i₁ - (M - q)) - (v i₁ - Auction.maxBid b) * w1 -
        (q - (M - Auction.maxBid b) * w1) = (v i₁ - M) * (1 - w1) := by ring
    rw [← sub_nonneg, this]
    nlinarith
  have h2 : q - (M - Auction.maxBid b) * w2 ≤
      (v i₂ - (M - q)) - (v i₂ - Auction.maxBid b) * w2 := by
    rw [hv2]
    have : (M - (M - q)) - (M - Auction.maxBid b) * w2 -
        (q - (M - Auction.maxBid b) * w2) = 0 := by ring
    rw [← sub_nonneg, this]
  have h3 : 2 * q - (M - Auction.maxBid b) ≤
      (q - (M - Auction.maxBid b) * w1) + (q - (M - Auction.maxBid b) * w2) := by
    have : (q - (M - Auction.maxBid b) * w1) + (q - (M - Auction.maxBid b) * w2) -
        (2 * q - (M - Auction.maxBid b)) = (M - Auction.maxBid b) * (1 - (w1 + w2)) := by ring
    rw [← sub_nonneg, this]
    nlinarith
  linarith
