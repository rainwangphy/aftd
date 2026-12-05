import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonLeafCoreObjective

/-!
# transversal_heavy_leaf_count_bound

Topic: combinatorics   Node: e2e729c75171

Provenance: helper lemma. Heavy-leaf cutoff for the bounded-core route to arXiv:2612.00371v1, Conjecture 8.2.

Suppose pairwise disjoint leaves have all their colors visible to F covered by the union of a family G of rows of size at most s. For η positive, the number of leaves whose visible fraction is at least η is at most |G|/η.
-/

theorem transversal_heavy_leaf_count_bound {V : Type*} [Fintype V] [DecidableEq V]
    (s : ℕ) (η : ℝ) (F G L : Finset (Finset V))
    (hs : 0 < s) (hη : 0 < η) (hG : ∀ E ∈ G, E.card ≤ s)
    (hdis : (L : Set (Finset V)).PairwiseDisjoint id)
    (hcover : (L.biUnion id) ∩ (F.biUnion id) ⊆ G.biUnion id) :
    (((L.filter (fun B => η ≤ (((B ∩ F.biUnion id).card : ℝ) / s))).card : ℝ) * η) ≤ (G.card:ℝ) := by
  have _ := hη
  let p := fun B : Finset V => η ≤ (((B ∩ F.biUnion id).card : ℝ) / s)
  let L' := L.filter p
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have h_disj : (L' : Set (Finset V)).PairwiseDisjoint (fun B => B ∩ F.biUnion id) := by
    intro B1 hB1 B2 hB2 hne
    rw [Finset.mem_coe, Finset.mem_filter] at hB1 hB2
    exact Disjoint.mono inf_le_left inf_le_left (hdis hB1.1 hB2.1 hne)
  have h_sub : L'.biUnion (fun B => B ∩ F.biUnion id) ⊆ G.biUnion id := by
    intro x hx
    rw [Finset.mem_biUnion] at hx ⊢
    rcases hx with ⟨B, hB, hxB⟩
    rw [Finset.mem_filter] at hB
    rw [Finset.mem_inter] at hxB
    rcases hxB with ⟨hxB1, hxB2⟩
    have hxL : x ∈ L.biUnion id := Finset.mem_biUnion.mpr ⟨B, hB.1, hxB1⟩
    have hxLF : x ∈ (L.biUnion id) ∩ (F.biUnion id) := Finset.mem_inter.mpr ⟨hxL, hxB2⟩
    exact Finset.mem_biUnion.mp (hcover hxLF)
  have h_card_sub : (L'.biUnion (fun B => B ∩ F.biUnion id)).card ≤ (G.biUnion id).card :=
    Finset.card_le_card h_sub
  have h_card_G : (G.biUnion id).card ≤ G.card * s :=
    Finset.card_biUnion_le_card_mul G id s hG
  have h_card_L' : (L'.biUnion (fun B => B ∩ F.biUnion id)).card = ∑ B ∈ L', (B ∩ F.biUnion id).card :=
    Finset.card_biUnion h_disj
  have h_sum_le : (L'.card : ℝ) * η * (s : ℝ) ≤ ∑ B ∈ L', (((B ∩ F.biUnion id).card : ℝ)) := by
    have h1 : ∀ B ∈ L', η * (s : ℝ) ≤ (((B ∩ F.biUnion id).card : ℝ)) := by
      intro B hB
      rw [Finset.mem_filter] at hB
      exact (le_div_iff₀ hs_pos).mp hB.2
    calc
      (L'.card : ℝ) * η * (s : ℝ) = (L'.card : ℝ) * (η * (s : ℝ)) := by ring
      _ = ∑ B ∈ L', (η * (s : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ B ∈ L', (((B ∩ F.biUnion id).card : ℝ)) := Finset.sum_le_sum h1
  have h_sum_cast : (∑ B ∈ L', (((B ∩ F.biUnion id).card : ℝ))) = (((L'.biUnion (fun B => B ∩ F.biUnion id)).card : ℕ) : ℝ) := by
    rw [h_card_L', Nat.cast_sum]
  have h_ineq : (L'.card : ℝ) * η * (s : ℝ) ≤ (G.card : ℝ) * (s : ℝ) := by
    calc
      (L'.card : ℝ) * η * (s : ℝ) ≤ ∑ B ∈ L', (((B ∩ F.biUnion id).card : ℝ)) := h_sum_le
      _ = (((L'.biUnion (fun B => B ∩ F.biUnion id)).card : ℕ) : ℝ) := h_sum_cast
      _ ≤ ((G.biUnion id).card : ℝ) := Nat.cast_le.mpr h_card_sub
      _ ≤ ((G.card * s : ℕ) : ℝ) := Nat.cast_le.mpr h_card_G
      _ = (G.card : ℝ) * (s : ℝ) := by push_cast; ring
  exact (mul_le_mul_iff_of_pos_right hs_pos).mp h_ineq
