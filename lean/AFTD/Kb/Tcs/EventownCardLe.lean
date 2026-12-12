import AFTD.Prelude
import AFTD.Kb.Tcs.DistinguishesComplementOfMinimal
import AFTD.Kb.Tcs.CardLeTwoPowOfDistinguishes

/-!
# eventown_card_le

Topic: combinatorics   Node: 436ad6ed878c

Provenance: formalization of a published result. Source: arXiv:2612.16887 Eventown theorem -- A Short Combinatorial Proof of the Eventown Theorem

Let X be a finite set, and let F be a family of subsets of X such that for all A, B ∈ F (including A = B), the intersection cardinality |A ∩ B| is even. Then |F| ≤ 2^{\lfloor |X| / 2 \rfloor}.
-/

/-- The Eventown theorem: any family of subsets of a finite set with pairwise even intersection sizes has cardinality at most 2^(|X| / 2). -/
theorem eventown_card_le {α : Type*} [DecidableEq α] (X : Finset α)
    (F : Finset (Finset α)) (hFX : ∀ A ∈ F, A ⊆ X)
    (heven : ∀ A ∈ F, ∀ B ∈ F, Even ((A ∩ B).card)) :
    F.card ≤ 2 ^ (X.card / 2) := by
  classical
  let P : Finset α → Prop := fun S => ∀ A ∈ F, ∀ B ∈ F, A ∩ S = B ∩ S → A = B
  let D : Finset (Finset α) := X.powerset.filter P
  have hX_in_D : X ∈ D := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨le_rfl, ?_⟩
    intro A hA B hB hEq
    have hA' : A ∩ X = A := Finset.inter_eq_left.mpr (hFX A hA)
    have hB' : B ∩ X = B := Finset.inter_eq_left.mpr (hFX B hB)
    rwa [hA', hB'] at hEq
  have hD_nonempty : D.Nonempty := ⟨X, hX_in_D⟩
  obtain ⟨S, hS_in_D, hS_min⟩ := Finset.exists_min_image D Finset.card hD_nonempty
  rw [Finset.mem_filter, Finset.mem_powerset] at hS_in_D
  obtain ⟨hSX, hdist⟩ := hS_in_D
  have hmin : ∀ S' ⊂ S, ¬ ∀ A ∈ F, ∀ B ∈ F, A ∩ S' = B ∩ S' → A = B := by
    intro S' hS' hdist'
    have hS'X : S' ⊆ X := hS'.1.trans hSX
    have hS'_in_D : S' ∈ D := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hS'X, hdist'⟩
    have h_card_le := hS_min S' hS'_in_D
    have h_card_lt := Finset.card_lt_card hS'
    omega
  have hdist_comp := distinguishes_complement_of_minimal X F hFX heven S hSX hdist hmin
  have hle1 := card_le_two_pow_of_distinguishes F S hdist
  have hle2 := card_le_two_pow_of_distinguishes F (X \ S) hdist_comp
  have hcard_diff : (X \ S).card = X.card - S.card := Finset.card_sdiff_of_subset hSX
  rw [hcard_diff] at hle2
  have hSX_card : S.card ≤ X.card := Finset.card_le_card hSX
  have hor : S.card ≤ X.card / 2 ∨ X.card - S.card ≤ X.card / 2 := by omega
  rcases hor with h1 | h2
  · have : 2 ^ S.card ≤ 2 ^ (X.card / 2) := Nat.pow_le_pow_right (by omega) h1
    exact hle1.trans this
  · have : 2 ^ (X.card - S.card) ≤ 2 ^ (X.card / 2) := Nat.pow_le_pow_right (by omega) h2
    exact hle2.trans this
