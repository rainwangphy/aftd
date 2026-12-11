import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsWeightedCoverage
import AFTD.Kb.GameTheoryEconomics.IsAlphaPmms
import AFTD.Kb.GameTheoryEconomics.PairwiseMaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# op_3408_coverage_two_agents_alpha_le_three_fourths

Topic: fair_division   Node: 5f93d9d6844d

Provenance: original. Related work: arXiv:2612.14349 Sec. 6, open problem 3

There exists a profile of weighted-coverage valuations for 2 agents over 4 goods such that any α-PMMS allocation satisfies α ≤ 3/4.
-/

open Finset

def op_3408_cov_F0 : Fin 4 → Finset (Fin 4) := ![( {1,3} : Finset (Fin 4)), ({0,2} : Finset (Fin 4)), ({1,2} : Finset (Fin 4)), ({0,3} : Finset (Fin 4))]
def op_3408_cov_F1 : Fin 4 → Finset (Fin 4) := ![( {1,3} : Finset (Fin 4)), ({1,2} : Finset (Fin 4)), ({0,2} : Finset (Fin 4)), ({0,3} : Finset (Fin 4))]
def op_3408_cov_Feat : Fin 2 → Fin 4 → Finset (Fin 4) := fun i => if i = 0 then op_3408_cov_F0 else op_3408_cov_F1
def op_3408_cov_vNat (i : Fin 2) (S : Finset (Fin 4)) : ℕ := (S.biUnion (op_3408_cov_Feat i)).card
def op_3408_cov_v (i : Fin 2) (S : Finset (Fin 4)) : ℝ := (op_3408_cov_vNat i S : ℝ)

lemma op_3408_cov_v_le_four (i : Fin 2) (S : Finset (Fin 4)) : op_3408_cov_v i S ≤ 4 := by
  simp only [op_3408_cov_v, op_3408_cov_vNat]
  have h := Finset.card_le_univ (S.biUnion (op_3408_cov_Feat i))
  simp only [Fintype.card_fin] at h
  exact_mod_cast h

lemma op_3408_cov_vNat_01 : op_3408_cov_vNat 0 ({0,1} : Finset (Fin 4)) = 4 := by decide
lemma op_3408_cov_vNat_23 : op_3408_cov_vNat 0 ({2,3} : Finset (Fin 4)) = 4 := by decide
lemma op_3408_cov_vNat_02 : op_3408_cov_vNat 1 ({0,2} : Finset (Fin 4)) = 4 := by decide
lemma op_3408_cov_vNat_13 : op_3408_cov_vNat 1 ({1,3} : Finset (Fin 4)) = 4 := by decide

lemma op_3408_cov_char0 : ∀ A : Finset (Fin 4), op_3408_cov_vNat 0 A = 4 ↔
    ({0,1} : Finset (Fin 4)) ⊆ A ∨ ({2,3} : Finset (Fin 4)) ⊆ A := by decide
lemma op_3408_cov_char1 : ∀ A : Finset (Fin 4), op_3408_cov_vNat 1 A = 4 ↔
    ({0,2} : Finset (Fin 4)) ⊆ A ∨ ({1,3} : Finset (Fin 4)) ⊆ A := by decide

lemma op_3408_cov_incompat : ∀ A0 A1 : Finset (Fin 4), Disjoint A0 A1 →
    (({0,1} : Finset (Fin 4)) ⊆ A0 ∨ ({2,3} : Finset (Fin 4)) ⊆ A0) →
    (({0,2} : Finset (Fin 4)) ⊆ A1 ∨ ({1,3} : Finset (Fin 4)) ⊆ A1) → False := by decide

lemma op_3408_cov_weighted (i : Fin 2) : is_weighted_coverage (op_3408_cov_v i) := by
  refine ⟨4, op_3408_cov_Feat i, fun _ => (1:ℝ), fun e => by norm_num, ?_⟩
  intro S
  simp only [op_3408_cov_v, op_3408_cov_vNat]
  rw [Finset.card_eq_sum_ones]
  norm_num

lemma op_3408_cov_pmms0 : (4:ℝ) ≤ pairwise_maximin_share (op_3408_cov_v 0) Finset.univ := by
  rw [pairwise_maximin_share]
  have hb : BddAbove (Set.range (fun (T : { T : Finset (Fin 4) // T ≤ (Finset.univ : Finset (Fin 4)) }) =>
      min (op_3408_cov_v 0 ↑T) (op_3408_cov_v 0 ((Finset.univ : Finset (Fin 4)) \ ↑T)))) :=
    ⟨4, by rintro _ ⟨T, rfl⟩; exact le_trans (min_le_left _ _) (op_3408_cov_v_le_four 0 _)⟩
  have hle := le_ciSup hb (⟨({0,1} : Finset (Fin 4)), by simp⟩ : { T : Finset (Fin 4) // T ≤ (Finset.univ : Finset (Fin 4)) })
  have hval : (4:ℝ) ≤ min (op_3408_cov_v 0 ({0,1} : Finset (Fin 4))) (op_3408_cov_v 0 ((Finset.univ : Finset (Fin 4)) \ ({0,1} : Finset (Fin 4)))) := by
    rw [show ((Finset.univ : Finset (Fin 4)) \ ({0,1} : Finset (Fin 4))) = ({2,3} : Finset (Fin 4)) from by decide]
    rw [show op_3408_cov_v 0 ({0,1} : Finset (Fin 4)) = 4 from by simp [op_3408_cov_v, op_3408_cov_vNat_01]]
    rw [show op_3408_cov_v 0 ({2,3} : Finset (Fin 4)) = 4 from by simp [op_3408_cov_v, op_3408_cov_vNat_23]]
    norm_num
  linarith

lemma op_3408_cov_pmms1 : (4:ℝ) ≤ pairwise_maximin_share (op_3408_cov_v 1) Finset.univ := by
  rw [pairwise_maximin_share]
  have hb : BddAbove (Set.range (fun (T : { T : Finset (Fin 4) // T ≤ (Finset.univ : Finset (Fin 4)) }) =>
      min (op_3408_cov_v 1 ↑T) (op_3408_cov_v 1 ((Finset.univ : Finset (Fin 4)) \ ↑T)))) :=
    ⟨4, by rintro _ ⟨T, rfl⟩; exact le_trans (min_le_left _ _) (op_3408_cov_v_le_four 1 _)⟩
  have hle := le_ciSup hb (⟨({0,2} : Finset (Fin 4)), by simp⟩ : { T : Finset (Fin 4) // T ≤ (Finset.univ : Finset (Fin 4)) })
  have hval : (4:ℝ) ≤ min (op_3408_cov_v 1 ({0,2} : Finset (Fin 4))) (op_3408_cov_v 1 ((Finset.univ : Finset (Fin 4)) \ ({0,2} : Finset (Fin 4)))) := by
    rw [show ((Finset.univ : Finset (Fin 4)) \ ({0,2} : Finset (Fin 4))) = ({1,3} : Finset (Fin 4)) from by decide]
    rw [show op_3408_cov_v 1 ({0,2} : Finset (Fin 4)) = 4 from by simp [op_3408_cov_v, op_3408_cov_vNat_02]]
    rw [show op_3408_cov_v 1 ({1,3} : Finset (Fin 4)) = 4 from by simp [op_3408_cov_v, op_3408_cov_vNat_13]]
    norm_num
  linarith

/-- Every PMMS approximation ratio for the two-agent four-good coverage instance is at most 3/4. -/
theorem op_3408_coverage_two_agents_alpha_le_three_fourths :
    ∃ v : Fin 2 → Finset (Fin 4) → ℝ,
      (∀ i, is_weighted_coverage (v i)) ∧
      ∀ (α : ℝ) (σ : Fin 4 → Fin 2), is_alpha_pmms α v σ → α ≤ 3 / 4 := by
  refine ⟨op_3408_cov_v, fun i => op_3408_cov_weighted i, ?_⟩
  intro α σ hα
  by_contra h
  push Not at h
  have hαpos : (0:ℝ) < α := by linarith
  have hunion : bundle_of σ 0 ∪ bundle_of σ 1 = Finset.univ := by
    ext x
    simp only [Finset.mem_union, bundle_of, Finset.mem_filter, Finset.mem_univ, true_and]
    have h' : σ x = 0 ∨ σ x = 1 := by
      have h2 : (σ x).val = 0 ∨ (σ x).val = 1 := by have := (σ x).isLt; omega
      rcases h2 with h2|h2
      · left; exact Fin.ext (by simpa using h2)
      · right; exact Fin.ext (by simpa using h2)
    simp [h']
  have hunion' : bundle_of σ 1 ∪ bundle_of σ 0 = Finset.univ := by rw [Finset.union_comm, hunion]
  have hdisj : Disjoint (bundle_of σ 0) (bundle_of σ 1) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [bundle_of, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    omega
  have h0 := hα 0 1 (by decide)
  have h1 := hα 1 0 (by decide)
  rw [hunion] at h0
  rw [hunion'] at h1
  have h40 : 4 * α ≤ op_3408_cov_v 0 (bundle_of σ 0) := by
    calc 4 * α = α * 4 := by ring
      _ ≤ α * pairwise_maximin_share (op_3408_cov_v 0) Finset.univ := by
          exact mul_le_mul_of_nonneg_left op_3408_cov_pmms0 (le_of_lt hαpos)
      _ ≤ op_3408_cov_v 0 (bundle_of σ 0) := h0
  have hv0gt : (3:ℝ) < op_3408_cov_v 0 (bundle_of σ 0) := by linarith
  have hnat0 : op_3408_cov_vNat 0 (bundle_of σ 0) = 4 := by
    have hcard : op_3408_cov_vNat 0 (bundle_of σ 0) ≤ 4 := by
      unfold op_3408_cov_vNat
      have := Finset.card_le_univ ((bundle_of σ 0).biUnion (op_3408_cov_Feat 0))
      simpa using this
    have hgt : 3 < op_3408_cov_vNat 0 (bundle_of σ 0) := by
      have h3 : (3:ℝ) < (op_3408_cov_vNat 0 (bundle_of σ 0) : ℝ) := by simpa [op_3408_cov_v] using hv0gt
      exact_mod_cast h3
    omega
  have hsub0 := (op_3408_cov_char0 (bundle_of σ 0)).mp hnat0
  have h41 : 4 * α ≤ op_3408_cov_v 1 (bundle_of σ 1) := by
    calc 4 * α = α * 4 := by ring
      _ ≤ α * pairwise_maximin_share (op_3408_cov_v 1) Finset.univ := by
          exact mul_le_mul_of_nonneg_left op_3408_cov_pmms1 (le_of_lt hαpos)
      _ ≤ op_3408_cov_v 1 (bundle_of σ 1) := h1
  have hv1gt : (3:ℝ) < op_3408_cov_v 1 (bundle_of σ 1) := by linarith
  have hnat1 : op_3408_cov_vNat 1 (bundle_of σ 1) = 4 := by
    have hcard : op_3408_cov_vNat 1 (bundle_of σ 1) ≤ 4 := by
      unfold op_3408_cov_vNat
      have := Finset.card_le_univ ((bundle_of σ 1).biUnion (op_3408_cov_Feat 1))
      simpa using this
    have hgt : 3 < op_3408_cov_vNat 1 (bundle_of σ 1) := by
      have h3 : (3:ℝ) < (op_3408_cov_vNat 1 (bundle_of σ 1) : ℝ) := by simpa [op_3408_cov_v] using hv1gt
      exact_mod_cast h3
    omega
  have hsub1 := (op_3408_cov_char1 (bundle_of σ 1)).mp hnat1
  exact op_3408_cov_incompat _ _ hdisj hsub0 hsub1
