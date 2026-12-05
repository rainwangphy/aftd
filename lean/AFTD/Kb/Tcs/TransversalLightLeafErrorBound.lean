import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonLeafCoreObjective

/-!
# transversal_light_leaf_error_bound

Topic: combinatorics   Node: ea7d1ec76421

Provenance: helper lemma. Light-leaf cutoff for the bounded-core route to arXiv:2612.00371v1, Conjecture 8.2.

Suppose the leaves are pairwise disjoint and each has at most an η fraction of colors visible to F. If all their visible colors lie in the union of a family G of rows of size at most s, then their total quadratic replacement error is at most |G|η/2. Rows of G need not themselves be in F.
-/

theorem transversal_light_leaf_error_bound {V : Type*} [Fintype V] [DecidableEq V]
    (s : ℕ) (η : ℝ) (F G L : Finset (Finset V))
    (hs : 0 < s) (hη : 0 ≤ η) (hG : ∀ E ∈ G, E.card ≤ s)
    (hdis : (L : Set (Finset V)).PairwiseDisjoint id)
    (hcover : (L.biUnion id) ∩ (F.biUnion id) ⊆ G.biUnion id)
    (hlight : ∀ B ∈ L, (((B ∩ F.biUnion id).card : ℝ) / s) ≤ η) :
    (∑ B ∈ L, ((((B ∩ F.biUnion id).card : ℝ) / s)^2)/2) ≤ (G.card:ℝ)*η/2 := by
  have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
  have hc : ∀ B ∈ L, ((B ∩ F.biUnion id).card : ℝ) ≤ η * (s:ℝ) := by
    intro B hB
    exact (div_le_iff₀ hsR).mp (hlight B hB)
  have hsum : ∑ B ∈ L, ((B ∩ F.biUnion id).card : ℝ) ≤ (G.card:ℝ) * (s:ℝ) := by
    have hN : ∑ B ∈ L, ((B ∩ F.biUnion id).card) ≤ G.card * s := by
      have hdisj : (L : Set (Finset V)).PairwiseDisjoint (fun B => B ∩ F.biUnion id) := by
        intro B1 hB1 B2 hB2 hne
        exact (hdis hB1 hB2 hne).mono (Finset.inter_subset_left) (Finset.inter_subset_left)
      have h1 : (L.biUnion (fun B => B ∩ F.biUnion id)).card
          = ∑ B ∈ L, (B ∩ F.biUnion id).card := Finset.card_biUnion hdisj
      have hsub : L.biUnion (fun B => B ∩ F.biUnion id) ⊆ G.biUnion id := by
        rw [Finset.biUnion_subset]
        intro B hB v hv
        rw [Finset.mem_inter] at hv
        obtain ⟨hvB, hvF⟩ := hv
        exact hcover (Finset.mem_inter.mpr ⟨Finset.subset_biUnion_of_mem id hB hvB, hvF⟩)
      have h2 : (L.biUnion (fun B => B ∩ F.biUnion id)).card ≤ (G.biUnion id).card :=
        Finset.card_le_card hsub
      have h3 : (G.biUnion id).card ≤ ∑ E ∈ G, E.card := Finset.card_biUnion_le
      have h4 : ∑ E ∈ G, E.card ≤ G.card * s := by
        calc ∑ E ∈ G, E.card ≤ ∑ E ∈ G, s := Finset.sum_le_sum (fun E hE => hG E hE)
          _ = G.card * s := by rw [Finset.sum_const, smul_eq_mul]
      omega
    have hcast : ((∑ B ∈ L, ((B ∩ F.biUnion id).card) : ℕ) : ℝ) ≤ ((G.card * s : ℕ) : ℝ) := by
      exact_mod_cast hN
    rw [Nat.cast_sum] at hcast
    push_cast at hcast
    exact hcast
  have hmain : ∑ B ∈ L, (((B ∩ F.biUnion id).card : ℝ))^2 ≤ (G.card:ℝ)*η*(s:ℝ)^2 := by
    have hηs : 0 ≤ η * (s:ℝ) := mul_nonneg hη (le_of_lt hsR)
    have step1 : ∑ B ∈ L, (((B ∩ F.biUnion id).card : ℝ))^2
        ≤ ∑ B ∈ L, ((B ∩ F.biUnion id).card : ℝ) * (η * (s:ℝ)) := by
      apply Finset.sum_le_sum
      intro B hB
      have hle := hc B hB
      have h0 : 0 ≤ ((B ∩ F.biUnion id).card : ℝ) := by positivity
      calc (((B ∩ F.biUnion id).card : ℝ))^2
          = ((B ∩ F.biUnion id).card : ℝ) * ((B ∩ F.biUnion id).card : ℝ) := by ring
        _ ≤ ((B ∩ F.biUnion id).card : ℝ) * (η * (s:ℝ)) := mul_le_mul_of_nonneg_left hle h0
    calc ∑ B ∈ L, (((B ∩ F.biUnion id).card : ℝ))^2
        ≤ ∑ B ∈ L, ((B ∩ F.biUnion id).card : ℝ) * (η * (s:ℝ)) := step1
      _ = (∑ B ∈ L, ((B ∩ F.biUnion id).card : ℝ)) * (η * (s:ℝ)) := by rw [Finset.sum_mul]
      _ ≤ ((G.card:ℝ) * (s:ℝ)) * (η * (s:ℝ)) := mul_le_mul_of_nonneg_right hsum hηs
      _ = (G.card:ℝ) * η * (s:ℝ)^2 := by ring
  have hs2 : (0:ℝ) < (s:ℝ)^2 := by positivity
  have step : ∑ B ∈ L, (((B ∩ F.biUnion id).card : ℝ) / s)^2 ≤ (G.card:ℝ)*η := by
    have e1 : ∑ B ∈ L, (((B ∩ F.biUnion id).card : ℝ) / s)^2
        = (∑ B ∈ L, (((B ∩ F.biUnion id).card : ℝ))^2) / (s:ℝ)^2 := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro B hB
      rw [div_pow]
    rw [e1, div_le_iff₀ hs2]
    exact hmain
  have step2 : ∑ B ∈ L, ((((B ∩ F.biUnion id).card : ℝ) / s)^2)/2 ≤ ((G.card:ℝ)*η)/2 := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right step (by norm_num : (0:ℝ) ≤ 2)
  exact step2
