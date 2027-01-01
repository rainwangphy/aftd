import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubmodularMmsFactor
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsSubmodular

/-!
# op_4842_negation

Topic: fair_division   Node: 2852d8b9bec7

Provenance: formalization of a published result. Source: arXiv:2612.48870 after Theorem 1.2

It is not true that for every positive epsilon, every two-agent instance with normalized monotone submodular valuations admits an allocation giving each agent at least c_2 minus epsilon times her two-agent maximin share.
-/

def op_4842_f0 : Fin 4 → Finset (Fin 3)
  | ⟨0, _⟩ => {0}
  | ⟨1, _⟩ => {1}
  | ⟨2, _⟩ => {1, 2}
  | ⟨3, _⟩ => {0, 2}

def op_4842_f1 : Fin 4 → Finset (Fin 3)
  | ⟨0, _⟩ => {0}
  | ⟨1, _⟩ => {1}
  | ⟨2, _⟩ => {0, 2}
  | ⟨3, _⟩ => {1, 2}

def op_4842_cov (i : Fin 2) (S : Finset (Fin 4)) : Finset (Fin 3) :=
  match i with
  | ⟨0, _⟩ => S.biUnion op_4842_f0
  | ⟨1, _⟩ => S.biUnion op_4842_f1

def op_4842_val_nat (i : Fin 2) (S : Finset (Fin 4)) : ℕ :=
  (op_4842_cov i S).card

def op_4842_v (i : Fin 2) (S : Finset (Fin 4)) : ℝ :=
  (op_4842_val_nat i S : ℝ)

def op_4842_P0 : Fin 4 → Fin 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1

def op_4842_P1 : Fin 4 → Fin 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0

lemma op_4842_mms_ge_0 : (3 : ℝ) ≤ maximin_share (op_4842_v 0) 2 := by
  unfold maximin_share
  have hP : (3 : ℝ) ≤ ⨅ k, op_4842_v 0 (bundle_of op_4842_P0 k) := by
    apply le_ciInf
    intro k
    fin_cases k
    · have : op_4842_val_nat 0 (bundle_of op_4842_P0 0) = 3 := by decide
      exact le_of_eq (congr_arg Nat.cast this).symm
    · have : op_4842_val_nat 0 (bundle_of op_4842_P0 1) = 3 := by decide
      exact le_of_eq (congr_arg Nat.cast this).symm
  refine le_trans hP ?_
  exact le_ciSup (Finite.bddAbove_range (fun P => ⨅ k, op_4842_v 0 (bundle_of P k))) op_4842_P0

lemma op_4842_mms_ge_1 : (3 : ℝ) ≤ maximin_share (op_4842_v 1) 2 := by
  unfold maximin_share
  have hP : (3 : ℝ) ≤ ⨅ k, op_4842_v 1 (bundle_of op_4842_P1 k) := by
    apply le_ciInf
    intro k
    fin_cases k
    · have : op_4842_val_nat 1 (bundle_of op_4842_P1 0) = 3 := by decide
      exact le_of_eq (congr_arg Nat.cast this).symm
    · have : op_4842_val_nat 1 (bundle_of op_4842_P1 1) = 3 := by decide
      exact le_of_eq (congr_arg Nat.cast this).symm
  refine le_trans hP ?_
  exact le_ciSup (Finite.bddAbove_range (fun P => ⨅ k, op_4842_v 1 (bundle_of P k))) op_4842_P1

lemma op_4842_barrier (σ : Fin 4 → Fin 2) :
    op_4842_val_nat 0 (bundle_of σ 0) ≤ 2 ∨ op_4842_val_nat 1 (bundle_of σ 1) ≤ 2 := by
  revert σ
  decide

lemma op_4842_submodular_mms_factor_two : submodular_mms_factor 2 = 3 / 4 := by
  unfold submodular_mms_factor
  norm_num

lemma op_4842_v_empty (i : Fin 2) : op_4842_v i ∅ = 0 := by
  unfold op_4842_v op_4842_val_nat op_4842_cov
  fin_cases i <;> simp

lemma op_4842_val_nat_mono (i : Fin 2) :
    ∀ (S T : Finset (Fin 4)), S ⊆ T → op_4842_val_nat i S ≤ op_4842_val_nat i T := by
  fin_cases i <;> decide

lemma op_4842_v_mono (i : Fin 2) : Monotone (op_4842_v i) := by
  intro S T hST
  unfold op_4842_v
  exact Nat.cast_le.mpr (op_4842_val_nat_mono i S T hST)

lemma op_4842_val_nat_submod (i : Fin 2) :
    ∀ (S T : Finset (Fin 4)) (j : Fin 4), S ⊆ T → j ∉ T →
      op_4842_val_nat i (insert j T) + op_4842_val_nat i S ≤
      op_4842_val_nat i (insert j S) + op_4842_val_nat i T := by
  fin_cases i <;> decide

lemma op_4842_v_submod (i : Fin 2) : is_submodular (op_4842_v i) := by
  intro S T j hST hj
  have h := op_4842_val_nat_submod i S T j hST hj
  have hR : (op_4842_val_nat i (insert j T) : ℝ) + (op_4842_val_nat i S : ℝ) ≤
            (op_4842_val_nat i (insert j S) : ℝ) + (op_4842_val_nat i T : ℝ) := by
    exact_mod_cast h
  unfold op_4842_v
  linarith

/-- Refutation of OP-4842: for two agents, a (c_2 - epsilon)-MMS allocation does not always exist for small epsilon. -/
theorem op_4842_negation :
    ¬ (∀ ε : ℝ, 0 < ε → ∀ (m : ℕ) (v : Fin 2 → Finset (Fin m) → ℝ),
      (∀ i, v i ∅ = 0 ∧ Monotone (v i) ∧ is_submodular (v i)) →
      ∃ σ : Fin m → Fin 2, ∀ i : Fin 2,
        (submodular_mms_factor 2 - ε) * maximin_share (v i) 2 ≤ v i (bundle_of σ i)) := by
  intro h
  have he : (0 : ℝ) < 1 / 16 := by norm_num
  have hval : ∀ i, op_4842_v i ∅ = 0 ∧ Monotone (op_4842_v i) ∧ is_submodular (op_4842_v i) := by
    intro i
    exact ⟨op_4842_v_empty i, op_4842_v_mono i, op_4842_v_submod i⟩
  obtain ⟨σ, hσ⟩ := h (1 / 16) he 4 op_4842_v hval
  have hbar := op_4842_barrier σ
  rw [op_4842_submodular_mms_factor_two] at hσ
  cases hbar with
  | inl h0 =>
    have h0_real : op_4842_v 0 (bundle_of σ 0) ≤ 2 := by
      unfold op_4842_v
      exact_mod_cast h0
    have hmms := op_4842_mms_ge_0
    have hσ0 := hσ 0
    linarith
  | inr h1 =>
    have h1_real : op_4842_v 1 (bundle_of σ 1) ≤ 2 := by
      unfold op_4842_v
      exact_mod_cast h1
    have hmms := op_4842_mms_ge_1
    have hσ1 := hσ 1
    linarith
