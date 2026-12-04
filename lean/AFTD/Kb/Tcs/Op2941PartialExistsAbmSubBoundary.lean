import AFTD.Prelude
import AFTD.Kb.Tcs.AbmIsMonotone
import AFTD.Kb.Tcs.IsAbmFunction
import AFTD.Kb.Tcs.AbmBoundary
import AFTD.Kb.Tcs.AbmMaxFalse
import AFTD.Kb.Tcs.AbmMinTrue
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# op_2941_partial_exists_abm_sub_boundary

Topic: combinatorics   Node: 840f02029f08

Provenance: formalization of a published result. Source: arXiv:2612.03877 Thm. 4.2

For every monotone Boolean function f on the n-dimensional hypercube, there exists an ABM function g whose boundary is contained in the boundary of f (arXiv:2612.03877, Theorem 4.2).
-/

open Classical

def op_2941_partial_exists_abm_sub_boundary_push_down {n : ℕ} (f : (Fin n → Bool) → Bool) (Y : Fin n → Bool) : (Fin n → Bool) → Bool :=
  fun a => if a = Y then false else f a

noncomputable def op_2941_partial_exists_abm_sub_boundary_true_points {n : ℕ} (f : (Fin n → Bool) → Bool) : Finset (Fin n → Bool) :=
  Finset.filter (fun x => f x = true) Finset.univ

theorem op_2941_partial_exists_abm_sub_boundary_push_down_monotone {n : ℕ} (f : (Fin n → Bool) → Bool) (hf : abm_is_monotone f)
    (Y : Fin n → Bool) (hY : Y ∈ abm_min_true f) : abm_is_monotone (op_2941_partial_exists_abm_sub_boundary_push_down f Y) := by
  intro a b hab
  simp only [op_2941_partial_exists_abm_sub_boundary_push_down]
  by_cases ha : a = Y
  · by_cases hb : b = Y
    · simp [ha, hb]
    · simp [ha, hb]
  · by_cases hb : b = Y
    · simp [ha, hb]
      have hlt : a < Y := lt_of_le_of_ne (hb ▸ hab) ha
      exact le_of_eq (hY.2 a hlt)
    · simp [ha, hb]
      exact hf hab

theorem op_2941_partial_exists_abm_sub_boundary_not_min_true_push_down_of_gt {n : ℕ} (f : (Fin n → Bool) → Bool)
    (X Y Z : Fin n → Bool) (hX : X ∈ abm_max_false f) (hXY : X < Y) (hYZ : Y < Z) :
    Z ∉ abm_min_true (op_2941_partial_exists_abm_sub_boundary_push_down f Y) := by
  intro hZ
  simp only [abm_min_true, Set.mem_ofPred_eq] at hZ
  obtain ⟨b, hbX, hbY⟩ : ∃ b, X b = false ∧ Y b = true := by
    by_contra! h
    have : Y ≤ X := by
      intro i
      cases hYi : Y i
      · exact Bool.false_le (X i)
      · have := h i
        rw [hYi] at this
        cases hXi : X i
        · specialize this hXi
          contradiction
        · rfl
    exact hXY.2 this
  obtain ⟨c, hcY, hcZ⟩ : ∃ c, Y c = false ∧ Z c = true := by
    by_contra! h
    have : Z ≤ Y := by
      intro i
      cases hZi : Z i
      · exact Bool.false_le (Y i)
      · have := h i
        rw [hZi] at this
        cases hYi : Y i
        · specialize this hYi
          contradiction
        · rfl
    exact hYZ.2 this
  have hbc : b ≠ c := by
    intro heq
    subst heq
    rw [hbY] at hcY
    contradiction
  let W : Fin n → Bool := fun a => if a = b then false else Z a
  have hWZ_lt : W < Z := by
    refine lt_of_le_of_ne (fun a => ?_) (fun heq => ?_)
    · dsimp [W]
      split_ifs with hab
      · exact Bool.false_le (Z a)
      · rfl
    · have hWb : W b = false := by dsimp [W]; rw [if_pos rfl]
      have hZb : Z b = true := by
        have : Y b ≤ Z b := hYZ.1 b
        rw [hbY] at this
        cases h : Z b
        · rw [h] at this
          have : ¬ (true ≤ false) := by decide
          contradiction
        · rfl
      have : W b = Z b := congr_fun heq b
      rw [hWb, hZb] at this
      contradiction
  have hW_ne_Y : W ≠ Y := by
    intro heq
    have hWc : W c = true := by
      dsimp [W]
      rw [if_neg (Ne.symm hbc), hcZ]
    have hYc : Y c = false := hcY
    have : W c = Y c := congr_fun heq c
    rw [hWc, hYc] at this
    contradiction
  have hXW_lt : X < W := by
    refine lt_of_le_of_ne (fun a => ?_) (fun heq => ?_)
    · dsimp [W]
      split_ifs with hab
      · subst hab
        rw [hbX]
      · exact le_trans (hXY.1 a) (hYZ.1 a)
    · have hWc : W c = true := by
        dsimp [W]
        rw [if_neg (Ne.symm hbc), hcZ]
      have hXc : X c = false := by
        have : X c ≤ Y c := hXY.1 c
        rw [hcY] at this
        cases h : X c
        · rfl
        · rw [h] at this
          have : ¬ (true ≤ false) := by decide
          contradiction
      have : W c = X c := congr_fun heq.symm c
      rw [hWc, hXc] at this
      contradiction
  have hfW : f W = true := hX.2 W hXW_lt
  have hf_Y_W : op_2941_partial_exists_abm_sub_boundary_push_down f Y W = true := by
    dsimp [op_2941_partial_exists_abm_sub_boundary_push_down]
    rw [if_neg hW_ne_Y, hfW]
  have := hZ.2 W hWZ_lt
  rw [hf_Y_W] at this
  contradiction

theorem op_2941_partial_exists_abm_sub_boundary_min_true_push_down_sub {n : ℕ} (f : (Fin n → Bool) → Bool)
    (X Y : Fin n → Bool) (hX : X ∈ abm_max_false f) (hY : Y ∈ abm_min_true f) (hXY : X ≤ Y) :
    abm_min_true (op_2941_partial_exists_abm_sub_boundary_push_down f Y) ⊆ abm_min_true f := by
  have hXY_lt : X < Y := lt_of_le_of_ne hXY (fun heq => by
    have h1 := hX.1
    have h2 := hY.1
    rw [heq] at h1
    rw [h1] at h2
    contradiction)
  intro Z hZ
  simp only [abm_min_true, Set.mem_ofPred_eq] at hZ ⊢
  have hfZ : f Z = true := by
    by_cases hZY : Z = Y
    · have := hZ.1
      dsimp [op_2941_partial_exists_abm_sub_boundary_push_down] at this
      rw [if_pos hZY] at this
      contradiction
    · have := hZ.1
      dsimp [op_2941_partial_exists_abm_sub_boundary_push_down] at this
      rw [if_neg hZY] at this
      exact this
  refine ⟨hfZ, fun W hWZ => ?_⟩
  by_cases hWY : W = Y
  · exfalso
    have hYZ : Y < Z := hWY ▸ hWZ
    exact op_2941_partial_exists_abm_sub_boundary_not_min_true_push_down_of_gt f X Y Z hX hXY_lt hYZ hZ
  · have := hZ.2 W hWZ
    dsimp [op_2941_partial_exists_abm_sub_boundary_push_down] at this
    rw [if_neg hWY] at this
    exact this

theorem op_2941_partial_exists_abm_sub_boundary_max_false_push_down_sub {n : ℕ} (f : (Fin n → Bool) → Bool)
    (Y : Fin n → Bool) (hY : Y ∈ abm_min_true f) :
    abm_max_false (op_2941_partial_exists_abm_sub_boundary_push_down f Y) ⊆ abm_max_false f ∪ {Y} := by
  intro Z hZ
  simp only [abm_max_false, Set.mem_ofPred_eq] at hZ
  by_cases hZY : Z = Y
  · right
    exact hZY
  · left
    simp only [abm_max_false, Set.mem_ofPred_eq]
    have hfZ : f Z = false := by
      have := hZ.1
      dsimp [op_2941_partial_exists_abm_sub_boundary_push_down] at this
      rw [if_neg hZY] at this
      exact this
    refine ⟨hfZ, fun W hZW => ?_⟩
    by_cases hWY : W = Y
    · rw [hWY]
      exact hY.1
    · have := hZ.2 W hZW
      dsimp [op_2941_partial_exists_abm_sub_boundary_push_down] at this
      rw [if_neg hWY] at this
      exact this

theorem op_2941_partial_exists_abm_sub_boundary_boundary_push_down_sub {n : ℕ} (f : (Fin n → Bool) → Bool)
    (X Y : Fin n → Bool) (hX : X ∈ abm_max_false f) (hY : Y ∈ abm_min_true f) (hXY : X ≤ Y) :
    abm_boundary (op_2941_partial_exists_abm_sub_boundary_push_down f Y) ⊆ abm_boundary f := by
  have h_min := op_2941_partial_exists_abm_sub_boundary_min_true_push_down_sub f X Y hX hY hXY
  have h_max := op_2941_partial_exists_abm_sub_boundary_max_false_push_down_sub f Y hY
  simp only [abm_boundary]
  intro z hz
  simp only [Set.mem_union] at hz ⊢
  rcases hz with hz | hz
  · left
    exact h_min hz
  · rcases h_max hz with hz | hz
    · right
      exact hz
    · left
      rw [hz]
      exact hY

theorem op_2941_partial_exists_abm_sub_boundary_antichain_of_no_comparable {n : ℕ} (f : (Fin n → Bool) → Bool) (hf : abm_is_monotone f)
    (h_no : ∀ X ∈ abm_max_false f, ∀ Y ∈ abm_min_true f, ¬ (X ≤ Y)) :
    IsAntichain (· ≤ ·) (abm_boundary f) := by
  intro u hu v hv hne
  simp only [abm_boundary, Set.mem_union] at hu hv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · intro hle
    have hlt : u < v := lt_of_le_of_ne hle hne
    have h1 : f u = false := hv.2 u hlt
    have h2 : f u = true := hu.1
    rw [h1] at h2; cases h2
  · intro hle
    have : f u ≤ f v := hf hle
    rw [hu.1, hv.1] at this
    have : ¬ (true ≤ false) := by decide
    contradiction
  · intro hle
    exact h_no u hu v hv hle
  · intro hle
    have hlt : u < v := lt_of_le_of_ne hle hne
    have h1 : f v = true := hu.2 v hlt
    have h2 : f v = false := hv.1
    rw [h1] at h2; cases h2

theorem op_2941_partial_exists_abm_sub_boundary_card_true_points_push_down {n : ℕ} (f : (Fin n → Bool) → Bool) (Y : Fin n → Bool)
    (hY : f Y = true) :
    (op_2941_partial_exists_abm_sub_boundary_true_points (op_2941_partial_exists_abm_sub_boundary_push_down f Y)).card <
      (op_2941_partial_exists_abm_sub_boundary_true_points f).card := by
  have hmem : Y ∈ op_2941_partial_exists_abm_sub_boundary_true_points f := by
    simp [op_2941_partial_exists_abm_sub_boundary_true_points, hY]
  have heq : op_2941_partial_exists_abm_sub_boundary_true_points (op_2941_partial_exists_abm_sub_boundary_push_down f Y) =
      (op_2941_partial_exists_abm_sub_boundary_true_points f).erase Y := by
    ext x
    simp only [op_2941_partial_exists_abm_sub_boundary_true_points, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase, op_2941_partial_exists_abm_sub_boundary_push_down]
    by_cases hx : x = Y
    · simp [hx]
    · simp [hx]
  rw [heq]
  exact Finset.card_erase_lt_of_mem hmem

theorem op_2941_partial_exists_abm_sub_boundary_aux {n : ℕ} (k : ℕ) :
    ∀ (f : (Fin n → Bool) → Bool), (op_2941_partial_exists_abm_sub_boundary_true_points f).card = k → abm_is_monotone f →
    ∃ g : (Fin n → Bool) → Bool, is_abm_function g ∧ abm_boundary g ⊆ abm_boundary f := by
  induction' k using Nat.strong_induction_on with k ih
  intro f hcard hf
  by_cases h_comp : ∃ X ∈ abm_max_false f, ∃ Y ∈ abm_min_true f, X ≤ Y
  · rcases h_comp with ⟨X, hX, Y, hY, hXY⟩
    let f' := op_2941_partial_exists_abm_sub_boundary_push_down f Y
    have hf' : abm_is_monotone f' := op_2941_partial_exists_abm_sub_boundary_push_down_monotone f hf Y hY
    have hsub : abm_boundary f' ⊆ abm_boundary f :=
      op_2941_partial_exists_abm_sub_boundary_boundary_push_down_sub f X Y hX hY hXY
    have hlt : (op_2941_partial_exists_abm_sub_boundary_true_points f').card < k := by
      rw [← hcard]
      exact op_2941_partial_exists_abm_sub_boundary_card_true_points_push_down f Y hY.1
    rcases ih (op_2941_partial_exists_abm_sub_boundary_true_points f').card hlt f' rfl hf' with ⟨g, hg_abm, hg_sub⟩
    exact ⟨g, hg_abm, hg_sub.trans hsub⟩
  · have h_no : ∀ X ∈ abm_max_false f, ∀ Y ∈ abm_min_true f, ¬ (X ≤ Y) := by
      intro X hX Y hY hle
      exact h_comp ⟨X, hX, Y, hY, hle⟩
    exact ⟨f, ⟨hf, op_2941_partial_exists_abm_sub_boundary_antichain_of_no_comparable f hf h_no⟩, subset_refl _⟩

/-- Theorem 4.2 of arXiv:2612.03877: existence of an ABM function with boundary inside B(f). -/
theorem op_2941_partial_exists_abm_sub_boundary {n : ℕ} (f : (Fin n → Bool) → Bool)
    (hf : abm_is_monotone f) :
    ∃ g : (Fin n → Bool) → Bool, is_abm_function g ∧ abm_boundary g ⊆ abm_boundary f := op_2941_partial_exists_abm_sub_boundary_aux (op_2941_partial_exists_abm_sub_boundary_true_points f).card f rfl hf
