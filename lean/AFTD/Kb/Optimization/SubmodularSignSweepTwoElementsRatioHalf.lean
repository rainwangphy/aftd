import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsSubmodular
import AFTD.Kb.Optimization.SubmodularSignSweep
import AFTD.Kb.Optimization.SubmodularPermPrefix
import AFTD.Kb.Optimization.SubmodularPrefixMarginal

/-!
# submodular_sign_sweep_two_elements_ratio_half

Topic: submodular   Node: aab503622d80

Provenance: helper lemma. arXiv:2612.43047, Section 3

There exists a non-negative submodular function f on Finset (Fin 2) with positive maximum such that the expected value of f on the output of SignSweep under a uniform random permutation is at most 1/2 of the maximum value of f over all subsets of Fin 2.
-/

def submodular_sign_sweep_two_elements_ratio_half_f : Finset (Fin 2) → ℝ :=
  fun S => if S = {0} then 1 else 0

lemma submodular_sign_sweep_two_elements_ratio_half_f_empty :
    submodular_sign_sweep_two_elements_ratio_half_f ∅ = 0 := if_neg (by decide)

lemma submodular_sign_sweep_two_elements_ratio_half_f_zero :
    submodular_sign_sweep_two_elements_ratio_half_f {0} = 1 := if_pos rfl

lemma submodular_sign_sweep_two_elements_ratio_half_f_one :
    submodular_sign_sweep_two_elements_ratio_half_f {1} = 0 := if_neg (by decide)

lemma submodular_sign_sweep_two_elements_ratio_half_f_univ :
    submodular_sign_sweep_two_elements_ratio_half_f Finset.univ = 0 := if_neg (by decide)

lemma submodular_sign_sweep_two_elements_ratio_half_perm_prefix_swap_two :
    submodular_perm_prefix (Equiv.swap (0 : Fin 2) 1) 2 = Finset.univ := by
  ext x
  simp only [submodular_perm_prefix, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro _; trivial
  · intro _
    refine ⟨(Equiv.swap (0 : Fin 2) 1).symm x, (by omega), by simp⟩

lemma submodular_sign_sweep_two_elements_ratio_half_perm_prefix_swap_one :
    submodular_perm_prefix (Equiv.swap (0 : Fin 2) 1) 1 = {1} := by
  ext x
  simp only [submodular_perm_prefix, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have : i = 0 := by omega
    subst this
    decide
  · intro h
    subst h
    refine ⟨0, by omega, by decide⟩

lemma submodular_sign_sweep_two_elements_ratio_half_f_prefix_marginal_swap_one :
    submodular_prefix_marginal submodular_sign_sweep_two_elements_ratio_half_f
      (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by
  dsimp [submodular_prefix_marginal]
  rw [submodular_sign_sweep_two_elements_ratio_half_perm_prefix_swap_two,
    submodular_sign_sweep_two_elements_ratio_half_perm_prefix_swap_one,
    submodular_sign_sweep_two_elements_ratio_half_f_univ,
    submodular_sign_sweep_two_elements_ratio_half_f_one]
  ring

lemma submodular_sign_sweep_two_elements_ratio_half_f_swap_sign_sweep_eq_zero :
    submodular_sign_sweep_two_elements_ratio_half_f
      (submodular_sign_sweep submodular_sign_sweep_two_elements_ratio_half_f
        (Equiv.swap (0 : Fin 2) 1)) = 0 := by
  have hnot : (0 : Fin 2) ∉ submodular_sign_sweep submodular_sign_sweep_two_elements_ratio_half_f
      (Equiv.swap 0 1) := by
    intro hmem
    simp only [submodular_sign_sweep, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter,
      Finset.mem_univ, true_and] at hmem
    obtain ⟨i, hi, hpi⟩ := hmem
    have hi1 : i = 1 := by
      have : (Equiv.swap (0 : Fin 2) 1) i = 0 := hpi
      revert this; fin_cases i <;> decide
    subst hi1
    rw [submodular_sign_sweep_two_elements_ratio_half_f_prefix_marginal_swap_one] at hi
    linarith
  dsimp [submodular_sign_sweep_two_elements_ratio_half_f]
  split_ifs with hS
  · rw [hS] at hnot
    exact False.elim (hnot (Finset.mem_singleton_self 0))
  · rfl

lemma submodular_sign_sweep_two_elements_ratio_half_fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by omega

lemma submodular_sign_sweep_two_elements_ratio_half_insert_one_zero :
    insert (1 : Fin 2) ({0} : Finset (Fin 2)) = Finset.univ := by
  ext x; fin_cases x <;> simp

lemma submodular_sign_sweep_two_elements_ratio_half_insert_zero_one :
    insert (0 : Fin 2) ({1} : Finset (Fin 2)) = Finset.univ := by
  ext x; fin_cases x <;> simp

lemma submodular_sign_sweep_two_elements_ratio_half_insert_zero_empty :
    insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0} := rfl

lemma submodular_sign_sweep_two_elements_ratio_half_insert_one_empty :
    insert (1 : Fin 2) (∅ : Finset (Fin 2)) = {1} := rfl

lemma submodular_sign_sweep_two_elements_ratio_half_fin2_subsets (S : Finset (Fin 2)) :
    S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
  · right; right; right
    ext x; fin_cases x <;> simp [*]
  · right; left
    ext x; fin_cases x <;> simp [*]
  · right; right; left
    ext x; fin_cases x <;> simp [*]
  · left
    ext x; fin_cases x <;> simp [*]

lemma submodular_sign_sweep_two_elements_ratio_half_f_submodular :
    is_submodular submodular_sign_sweep_two_elements_ratio_half_f := by
  intro S T j hST hj
  rcases submodular_sign_sweep_two_elements_ratio_half_fin2_subsets S with rfl | rfl | rfl | rfl <;>
  rcases submodular_sign_sweep_two_elements_ratio_half_fin2_subsets T with rfl | rfl | rfl | rfl <;>
  rcases submodular_sign_sweep_two_elements_ratio_half_fin2_cases j with rfl | rfl
  all_goals
    first
    | exact le_rfl
    | (exfalso; revert hST; decide)
    | (exfalso; revert hj; decide)
    | (rw [submodular_sign_sweep_two_elements_ratio_half_insert_one_zero,
           submodular_sign_sweep_two_elements_ratio_half_insert_one_empty,
           submodular_sign_sweep_two_elements_ratio_half_f_univ,
           submodular_sign_sweep_two_elements_ratio_half_f_zero,
           submodular_sign_sweep_two_elements_ratio_half_f_one,
           submodular_sign_sweep_two_elements_ratio_half_f_empty]; norm_num)
    | (rw [submodular_sign_sweep_two_elements_ratio_half_insert_zero_one,
           submodular_sign_sweep_two_elements_ratio_half_insert_zero_empty,
           submodular_sign_sweep_two_elements_ratio_half_f_univ,
           submodular_sign_sweep_two_elements_ratio_half_f_one,
           submodular_sign_sweep_two_elements_ratio_half_f_zero,
           submodular_sign_sweep_two_elements_ratio_half_f_empty]; norm_num)

lemma submodular_sign_sweep_two_elements_ratio_half_sum_perm (F : Equiv.Perm (Fin 2) → ℝ) :
    (∑ π : Equiv.Perm (Fin 2), F π) = F 1 + F (Equiv.swap 0 1) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext π
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    fin_cases π <;> decide
  rw [Finset.sum_congr huniv (fun _ _ => rfl)]
  rw [Finset.sum_insert]
  · rw [Finset.sum_singleton]
  · simp only [Finset.mem_singleton]
    intro h
    have : (1 : Equiv.Perm (Fin 2)) 0 = (Equiv.swap 0 1) 0 := by rw [h]
    revert this; decide

/-- On two elements, SignSweep has expected approximation ratio at most 1/2 for non-negative submodular maximization. -/
theorem submodular_sign_sweep_two_elements_ratio_half :
    ∃ (f : Finset (Fin 2) → ℝ),
      (∀ S, 0 ≤ f S) ∧ is_submodular f ∧ (∃ S, 0 < f S) ∧
      ((∑ π : Equiv.Perm (Fin 2), f (submodular_sign_sweep f π)) / (Nat.factorial 2 : ℝ)) ≤
        (1 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty f := by
  use submodular_sign_sweep_two_elements_ratio_half_f
  refine ⟨?_, submodular_sign_sweep_two_elements_ratio_half_f_submodular, ?_, ?_⟩
  · intro S
    dsimp [submodular_sign_sweep_two_elements_ratio_half_f]; split_ifs <;> norm_num
  · use {0}
    rw [submodular_sign_sweep_two_elements_ratio_half_f_zero]; norm_num
  · rw [submodular_sign_sweep_two_elements_ratio_half_sum_perm]
    rw [submodular_sign_sweep_two_elements_ratio_half_f_swap_sign_sweep_eq_zero]
    have h1 : submodular_sign_sweep_two_elements_ratio_half_f
        (submodular_sign_sweep submodular_sign_sweep_two_elements_ratio_half_f 1) ≤ 1 := by
      dsimp [submodular_sign_sweep_two_elements_ratio_half_f]; split_ifs <;> norm_num
    have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [hfac]
    have hsup : 1 ≤ Finset.univ.sup' Finset.univ_nonempty
        submodular_sign_sweep_two_elements_ratio_half_f := by
      have : submodular_sign_sweep_two_elements_ratio_half_f {0} ≤
          Finset.univ.sup' Finset.univ_nonempty submodular_sign_sweep_two_elements_ratio_half_f :=
        Finset.le_sup' submodular_sign_sweep_two_elements_ratio_half_f (Finset.mem_univ {0})
      rwa [submodular_sign_sweep_two_elements_ratio_half_f_zero] at this
    linarith
