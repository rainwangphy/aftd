import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FirstPriceWinProb
import AFTD.Kb.GameTheoryEconomics.AuctionMaxBid

/-!
# firstPriceWinProb_add_le_one

Topic: mechanism_design   Node: eb4e5517e4a0

Provenance: helper lemma. scout/2612-11418-a-square-root-revenue-shortfall-in-first-price-auctions.md:146

For any finite nontrivial type I with decidable equality, bid profile b : I → ℝ, and two distinct bidders i₁ ≠ i₂, the sum of their winning probabilities firstPriceWinProb b i₁ + firstPriceWinProb b i₂ is at most 1.
-/

/-- The sum of winning probabilities for any two distinct bidders in a first-price auction is at most 1. -/
theorem firstPriceWinProb_add_le_one {I : Type*} [Fintype I] [Nontrivial I] [DecidableEq I]
    (b : I → ℝ) (i₁ i₂ : I) (hne : i₁ ≠ i₂) :
    firstPriceWinProb b i₁ + firstPriceWinProb b i₂ ≤ 1 := by
  rw [firstPriceWinProb, firstPriceWinProb]
  split_ifs with h1 h2 h3
  · set s := Finset.univ.filter (fun j => b j = Auction.maxBid b)
    have hi1 : i₁ ∈ s := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h1⟩
    have hi2 : i₂ ∈ s := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h2⟩
    have hsub : {i₁, i₂} ⊆ s := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard : 2 ≤ s.card := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hne] at this
    have hn' : (2 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hcard
    have : (1 : ℝ) / (s.card : ℝ) + 1 / (s.card : ℝ) = 2 / (s.card : ℝ) := by ring
    rw [this]
    exact div_le_one_of_le₀ hn' (by linarith)
  · set s := Finset.univ.filter (fun j => b j = Auction.maxBid b)
    have hi1 : i₁ ∈ s := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h1⟩
    have hcard : 1 ≤ s.card := Finset.card_pos.mpr ⟨i₁, hi1⟩
    rw [add_zero]
    have hn' : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hcard
    exact div_le_one_of_le₀ hn' (by linarith)
  · set s := Finset.univ.filter (fun j => b j = Auction.maxBid b)
    have hi2 : i₂ ∈ s := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h3⟩
    have hcard : 1 ≤ s.card := Finset.card_pos.mpr ⟨i₂, hi2⟩
    rw [zero_add]
    have hn' : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hcard
    exact div_le_one_of_le₀ hn' (by linarith)
  · linarith
