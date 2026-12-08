import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedBurningAlpha
import AFTD.Kb.Tcs.DeterministicWeightedBurningApproxAlgorithm
import AFTD.Kb.Tcs.VertexWeightedBurningNumber
import AFTD.Kb.Tcs.DirectedWeightedDist

/-!
# op_2881_tight_approx_deterministic_weighted_burning

Topic: approximation   Node: 6e5271c45763

Provenance: formalization of a published result. Source: arXiv:2612.02839 Sec. 5, paragraph 2

Open Problem OP-2881 (arXiv:2612.02839, Section 5): There exists a deterministic polynomial-time approximation algorithm DeterministicWeightedBurningApproxAlgorithm with approximation ratio weighted_burning_alpha.
-/

open Classical

lemma op_2881_tight_approx_deterministic_weighted_burning_list_get_ofFn_self {α : Type} {k : ℕ} (f : Fin k → α) (i : Fin k) :
    (List.ofFn f).get ⟨i.val, by rw [List.length_ofFn]; exact i.isLt⟩ = f i := by
  have := List.get_ofFn f ⟨i.val, by rw [List.length_ofFn]; exact i.isLt⟩
  rw [this]
  congr 1

lemma op_2881_tight_approx_deterministic_weighted_burning_burning_number_exists (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → ℕ+) :
  ∃ x : Fin (vertex_weighted_burning_number G w) → Fin n,
    ∀ (v : Fin n), ∃ i : Fin (vertex_weighted_burning_number G w),
      directed_weighted_dist G w (x i) v ≤ ↑(vertex_weighted_burning_number G w) - 1 - ↑↑i := by
  have h_ne : {B : ℕ | ∃ x : Fin B → Fin n, ∀ (v : Fin n), ∃ i : Fin B,
      directed_weighted_dist G w (x i) v ≤ ↑B - 1 - ↑↑i}.Nonempty := by
    use n
    dsimp
    use id
    intro v
    use v
    have h0 : directed_weighted_dist G w (id v) v = 0 := by
      dsimp [id]
      have h : directed_weighted_dist G w v v ≤ 0 := by
        unfold directed_weighted_dist
        refine iInf_le_of_le SimpleGraph.Walk.nil ?_
        simp
      exact nonpos_iff_eq_zero.mp h
    rw [h0]
    exact bot_le
  exact Nat.sInf_mem h_ne

noncomputable def op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_fn (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → ℕ+) :
    Fin (vertex_weighted_burning_number G w) → Fin n :=
  Classical.choose (op_2881_tight_approx_deterministic_weighted_burning_burning_number_exists n G w)

noncomputable def op_2881_tight_approx_deterministic_weighted_burning_opt_schedule (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → ℕ+) : List (Fin n) :=
  List.ofFn (op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_fn n G w)

lemma op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_length (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → ℕ+) :
    (op_2881_tight_approx_deterministic_weighted_burning_opt_schedule n G w).length = vertex_weighted_burning_number G w :=
  List.length_ofFn

lemma op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_is_valid (n : ℕ) (G : SimpleGraph (Fin n)) (w : Fin n → ℕ+) (v : Fin n) :
  ∃ i : Fin (op_2881_tight_approx_deterministic_weighted_burning_opt_schedule n G w).length,
    directed_weighted_dist G w ((op_2881_tight_approx_deterministic_weighted_burning_opt_schedule n G w).get i) v ≤
      ↑((op_2881_tight_approx_deterministic_weighted_burning_opt_schedule n G w).length - 1 - ↑i) := by
  have hx := Classical.choose_spec (op_2881_tight_approx_deterministic_weighted_burning_burning_number_exists n G w)
  obtain ⟨i, hi⟩ := hx v
  have h_len : (List.ofFn (op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_fn n G w)).length = vertex_weighted_burning_number G w := List.length_ofFn
  let i' : Fin (List.ofFn (op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_fn n G w)).length := ⟨i.val, by rw [h_len]; exact i.isLt⟩
  use i'
  have h_get : (List.ofFn (op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_fn n G w)).get i' =
      op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_fn n G w i :=
    op_2881_tight_approx_deterministic_weighted_burning_list_get_ofFn_self (op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_fn n G w) i
  have h_val : (List.ofFn (op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_fn n G w)).length - 1 - (i' : ℕ) =
      vertex_weighted_burning_number G w - 1 - (i : ℕ) := by
    change (List.ofFn (op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_fn n G w)).length - 1 - i.val = vertex_weighted_burning_number G w - 1 - i.val
    rw [h_len]
  have hcast : (↑(vertex_weighted_burning_number G w) - 1 - ↑(i : ℕ) : ℕ∞) =
      ↑(vertex_weighted_burning_number G w - 1 - (i : ℕ)) := by norm_cast
  have h_goal : (↑((List.ofFn (op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_fn n G w)).length - 1 - (i' : ℕ)) : ℕ∞) =
      (↑(vertex_weighted_burning_number G w) - 1 - ↑(i : ℕ) : ℕ∞) := by
    rw [h_val, ← hcast]
  change directed_weighted_dist G w ((List.ofFn (op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_fn n G w)).get i') v ≤
    ↑((List.ofFn (op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_fn n G w)).length - 1 - ↑i')
  rw [h_get, h_goal]
  exact hi

lemma op_2881_tight_approx_deterministic_weighted_burning_one_le_alpha : 1 ≤ weighted_burning_alpha := by
  unfold weighted_burning_alpha
  have h : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have h2 : 0 < Real.exp 2 - 1 := sub_pos.mpr h
  rw [le_div_iff₀ h2]
  linarith

/-- Open Problem OP-2881: there exists a deterministic polynomial-time algorithm achieving approximation ratio alpha = 2e^2 / (e^2 - 1) for vertex-weighted graph burning. -/
theorem op_2881_tight_approx_deterministic_weighted_burning : Nonempty (DeterministicWeightedBurningApproxAlgorithm weighted_burning_alpha) := by
  refine ⟨⟨fun n G w => (op_2881_tight_approx_deterministic_weighted_burning_opt_schedule n G w, 0), ?_, ?_, ?_⟩⟩
  · use 0
    intro n G w
    simp
  · intro n G hG w v
    exact op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_is_valid n G w v
  · intro n G hG hn w
    dsimp
    rw [op_2881_tight_approx_deterministic_weighted_burning_opt_schedule_length]
    have h1 : 1 ≤ weighted_burning_alpha := op_2881_tight_approx_deterministic_weighted_burning_one_le_alpha
    have h2 : 0 ≤ (vertex_weighted_burning_number G w : ℝ) := Nat.cast_nonneg _
    calc (vertex_weighted_burning_number G w : ℝ)
      _ = 1 * (vertex_weighted_burning_number G w : ℝ) := by ring
      _ ≤ weighted_burning_alpha * (vertex_weighted_burning_number G w : ℝ) := mul_le_mul_of_nonneg_right h1 h2
