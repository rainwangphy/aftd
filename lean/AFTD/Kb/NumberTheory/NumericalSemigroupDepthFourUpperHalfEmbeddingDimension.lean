import AFTD.Prelude
import AFTD.Kb.Tcs.NumericalSemigroup
import AFTD.Kb.NumberTheory.NumericalSemigroupConductor
import AFTD.Kb.Tcs.NumericalSemigroupMultiplicity
import AFTD.Kb.NumberTheory.NumericalSemigroupMinimalGenerators
import AFTD.Kb.NumberTheory.NumericalSemigroupEmbeddingDimension

/-!
# numerical_semigroup_depth_four_upper_half_embedding_dimension

Topic: elementary_number_theory   Node: 34b8a765f5e1

Provenance: helper lemma. arXiv:2612.31370 -- Eliahou's number and Wilf's conjecture at depth four: the first level, Lemma 3.2 (c)

Let S be a numerical semigroup with conductor c = 3m + δ and 1 ≤ δ ≤ m, where m is its multiplicity. Suppose that every minimal generator g < c of S other than m satisfies 2 * m + δ ≤ 2 * g and g < m + δ, and let x be the number of such minimal generators. Let A be the number of minimal generators of S in [c, c + m). Then the embedding dimension of S is 1 + x + A.
-/

theorem numerical_semigroup_depth_four_upper_half_embedding_dimension_cond_mem (S : NumericalSemigroup) :
    ∀ n ≥ numerical_semigroup_conductor S, n ∈ (S.toAddSubmonoid : Set ℕ) := by
  intro n hn
  dsimp [numerical_semigroup_conductor] at hn ⊢
  let T := {c : ℕ | ∀ k ≥ c, k ∈ (S.toAddSubmonoid : Set ℕ)}
  have hT_nonempty : T.Nonempty := by
    rcases Set.Finite.bddAbove S.finite_compl with ⟨N, hN⟩
    refine ⟨N + 1, ?_⟩
    intro k hk
    by_contra hnotin
    have hcompl : k ∈ ((S.toAddSubmonoid : Set ℕ)ᶜ) := hnotin
    have hle : k ≤ N := hN hcompl
    omega
  have hmem : sInf T ∈ T := Nat.sInf_mem hT_nonempty
  exact hmem n hn

theorem numerical_semigroup_depth_four_upper_half_embedding_dimension_mult_mem (S : NumericalSemigroup) :
    numerical_semigroup_multiplicity S ∈ (S.toAddSubmonoid : Set ℕ) ∧
    0 < numerical_semigroup_multiplicity S := by
  dsimp [numerical_semigroup_multiplicity]
  let T : Set ℕ := {x ∈ (S.toAddSubmonoid : Set ℕ) | 0 < x}
  have hT_nonempty : T.Nonempty := by
    rcases (Set.Finite.bddAbove S.finite_compl) with ⟨N, hN⟩
    refine ⟨N + 1, ?_, Nat.succ_pos N⟩
    by_contra hmem
    have hcompl : N + 1 ∈ ((S.toAddSubmonoid : Set ℕ)ᶜ) := hmem
    have hle : N + 1 ≤ N := hN hcompl
    omega
  have hmT : sInf T ∈ T := Nat.sInf_mem hT_nonempty
  exact ⟨hmT.1, hmT.2⟩

theorem numerical_semigroup_depth_four_upper_half_embedding_dimension_mult_mem_minimal_generators (S : NumericalSemigroup) :
    numerical_semigroup_multiplicity S ∈ numerical_semigroup_minimal_generators S := by
  dsimp [numerical_semigroup_minimal_generators, numerical_semigroup_multiplicity]
  let T : Set ℕ := {x ∈ (S.toAddSubmonoid : Set ℕ) | 0 < x}
  have hT_nonempty : T.Nonempty := by
    rcases (Set.Finite.bddAbove S.finite_compl) with ⟨N, hN⟩
    refine ⟨N + 1, ?_, Nat.succ_pos N⟩
    by_contra hmem
    have hcompl : N + 1 ∈ ((S.toAddSubmonoid : Set ℕ)ᶜ) := hmem
    have hle : N + 1 ≤ N := hN hcompl
    omega
  have hmT : sInf T ∈ T := Nat.sInf_mem hT_nonempty
  refine ⟨hmT.1, hmT.2, ?_⟩
  intro y hy z hz hy_pos hz_pos heq
  have hyT : y ∈ T := ⟨hy, hy_pos⟩
  have hle : sInf T ≤ y := Nat.sInf_le hyT
  have heq' : sInf T = y + z := heq
  omega

theorem numerical_semigroup_depth_four_upper_half_embedding_dimension_min_gen_lt_c_add_m (S : NumericalSemigroup)
    (hc_pos : 0 < numerical_semigroup_conductor S)
    (z : ℕ) (hz : z ∈ numerical_semigroup_minimal_generators S) :
    z < numerical_semigroup_conductor S + numerical_semigroup_multiplicity S := by
  let c := numerical_semigroup_conductor S
  let m := numerical_semigroup_multiplicity S
  by_contra hge
  have hm_props := numerical_semigroup_depth_four_upper_half_embedding_dimension_mult_mem S
  have hz_min : ∀ y ∈ (S.toAddSubmonoid : Set ℕ), ∀ w ∈ (S.toAddSubmonoid : Set ℕ),
      0 < y → 0 < w → z ≠ y + w := by
    dsimp [numerical_semigroup_minimal_generators] at hz
    exact hz.2.2
  have h_zm_ge : c ≤ z - m := by omega
  have h_zm_in : z - m ∈ (S.toAddSubmonoid : Set ℕ) :=
    numerical_semigroup_depth_four_upper_half_embedding_dimension_cond_mem S (z - m) h_zm_ge
  have h_zm_pos : 0 < z - m := by omega
  have h_decomp : z = m + (z - m) := by omega
  exact hz_min m hm_props.1 (z - m) h_zm_in hm_props.2 h_zm_pos h_decomp

/-- The embedding dimension of a depth-four numerical semigroup with upper-half first-level generators equals 1 + x + A. -/
theorem numerical_semigroup_depth_four_upper_half_embedding_dimension
    (S : NumericalSemigroup) (δ : ℕ)
    (hc : numerical_semigroup_conductor S = 3 * numerical_semigroup_multiplicity S + δ)
    (hδ : 1 ≤ δ ∧ δ ≤ numerical_semigroup_multiplicity S)
    (h_upper : ∀ g ∈ numerical_semigroup_minimal_generators S ∩ Set.Iio (numerical_semigroup_conductor S),
      g ≠ numerical_semigroup_multiplicity S →
      2 * numerical_semigroup_multiplicity S + δ ≤ 2 * g ∧
      g < numerical_semigroup_multiplicity S + δ) :
    let m := numerical_semigroup_multiplicity S
    let c := numerical_semigroup_conductor S
    let P_L_other := (numerical_semigroup_minimal_generators S ∩ Set.Iio c) \ {m}
    let x := P_L_other.ncard
    let A := (numerical_semigroup_minimal_generators S ∩ Set.Ico c (c + m)).ncard
    numerical_semigroup_embedding_dimension S = 1 + x + A := by
  intro m c P_L_other x A
  have hc_pos : 0 < c := by
    dsimp [c]
    omega
  have hm_lt_c : m < c := by
    dsimp [c]
    omega
  have hG_lt : ∀ z ∈ numerical_semigroup_minimal_generators S, z < c + m := by
    intro z hz
    exact numerical_semigroup_depth_four_upper_half_embedding_dimension_min_gen_lt_c_add_m S hc_pos z hz
  let G := numerical_semigroup_minimal_generators S
  let P_L := G ∩ Set.Iio c
  let P_c := G ∩ Set.Ico c (c + m)
  have hG_decomp : G = P_L ∪ P_c := by
    ext z
    simp only [Set.mem_union]
    constructor
    · intro hz
      have hz_lt := hG_lt z hz
      by_cases hzc : z < c
      · left; exact ⟨hz, hzc⟩
      · right
        have : c ≤ z := by omega
        exact ⟨hz, this, hz_lt⟩
    · rintro (⟨hz, -⟩ | ⟨hz, -⟩) <;> exact hz
  have h_disj : Disjoint P_L P_c := by
    refine Disjoint.mono Set.inter_subset_right ?_ (Set.Iio_disjoint_Ici (le_refl c))
    exact Set.inter_subset_right.trans Set.Ico_subset_Ici_self
  have hPL_fin : P_L.Finite := (Set.finite_Iio c).inter_of_right _
  have hPc_fin : P_c.Finite := (Set.finite_Ico c (c + m)).inter_of_right _
  have h_card_G : G.ncard = P_L.ncard + P_c.ncard := by
    rw [hG_decomp, Set.ncard_union_eq h_disj hPL_fin hPc_fin]
  have hm_in_PL : m ∈ P_L := by
    refine ⟨numerical_semigroup_depth_four_upper_half_embedding_dimension_mult_mem_minimal_generators S, ?_⟩
    rw [Set.mem_Iio]
    exact hm_lt_c
  have h_card_PL : P_L.ncard = 1 + x := by
    have hsub : ({m} : Set ℕ) ⊆ P_L := Set.singleton_subset_iff.mpr hm_in_PL
    have h := Set.ncard_sdiff_add_ncard_of_subset hsub hPL_fin
    rw [Set.ncard_singleton] at h
    have hx : (P_L \ {m}).ncard = x := rfl
    omega
  change G.ncard = 1 + x + A
  have hA : P_c.ncard = A := rfl
  rw [h_card_G, h_card_PL, hA]
