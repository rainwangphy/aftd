import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Knapsack5ExpectedOfflineOpt
import AFTD.Kb.GameTheoryEconomics.Knapsack5Weight
import AFTD.Kb.GameTheoryEconomics.Knapsack5PrincipalVal
import AFTD.Kb.GameTheoryEconomics.Knapsack5Prob
import AFTD.Kb.GameTheoryEconomics.Knapsack5Feasible

/-!
# knapsack5_expected_offline_opt_eq

Topic: mechanism_design   Node: 7829b97415bf

Provenance: formalization of a published result. Source: arXiv:2611.33095 Section 3

The expected offline optimum in the five-item knapsack instance equals 1011/50, i.e., knapsack5_expected_offline_opt = 1011 / 50.
-/

def knapsack5_expected_offline_opt_eq_principal_val_nat : Bool × Bool × Bool → Fin 5 → ℕ :=
fun (a, b, j) i => match i with
  | 0 => if a then 9 else 0
  | 1 => if b then 9 else 0
  | 2 => 3
  | 3 => 10
  | _ => if j then 900 else 0

instance knapsack5_expected_offline_opt_eq_feasible_dec : DecidablePred knapsack5_feasible :=
  fun S => inferInstanceAs (Decidable (∑ i ∈ S, knapsack5_weight i ≤ 3))

def knapsack5_expected_offline_opt_eq_opt_val_nat (ω : Bool × Bool × Bool) : ℕ :=
  match ω with
  | (true, true, true) => 900
  | (true, false, true) => 900
  | (false, true, true) => 900
  | (false, false, true) => 900
  | (true, true, false) => 18
  | (true, false, false) => 12
  | (false, true, false) => 10
  | (false, false, false) => 10

lemma knapsack5_expected_offline_opt_eq_nat_le_opt (ω : Bool × Bool × Bool) (S : Finset (Fin 5))
    (hS : knapsack5_feasible S) :
    ∑ i ∈ S, knapsack5_expected_offline_opt_eq_principal_val_nat ω i ≤
      knapsack5_expected_offline_opt_eq_opt_val_nat ω := by
  revert ω S hS
  decide

lemma knapsack5_expected_offline_opt_eq_nat_exists_opt (ω : Bool × Bool × Bool) :
    ∃ S : Finset (Fin 5), knapsack5_feasible S ∧
      ∑ i ∈ S, knapsack5_expected_offline_opt_eq_principal_val_nat ω i =
        knapsack5_expected_offline_opt_eq_opt_val_nat ω := by
  revert ω
  decide

lemma knapsack5_expected_offline_opt_eq_principal_val_eq_nat (ω : Bool × Bool × Bool) (i : Fin 5) :
    knapsack5_principal_val ω i = (knapsack5_expected_offline_opt_eq_principal_val_nat ω i : ℝ) := by
  rcases ω with ⟨a, b, j⟩
  fin_cases i <;> cases a <;> cases b <;> cases j <;>
    simp [knapsack5_principal_val, knapsack5_expected_offline_opt_eq_principal_val_nat]

lemma knapsack5_expected_offline_opt_eq_sum_val_eq_nat (ω : Bool × Bool × Bool) (S : Finset (Fin 5)) :
    ∑ i ∈ S, knapsack5_principal_val ω i =
      ((∑ i ∈ S, knapsack5_expected_offline_opt_eq_principal_val_nat ω i : ℕ) : ℝ) := by
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl (fun i _ => knapsack5_expected_offline_opt_eq_principal_val_eq_nat ω i)

lemma knapsack5_expected_offline_opt_eq_sSup_eq (ω : Bool × Bool × Bool) :
    sSup {r : ℝ | ∃ S : Finset (Fin 5), knapsack5_feasible S ∧ r = ∑ i ∈ S, knapsack5_principal_val ω i} =
      (knapsack5_expected_offline_opt_eq_opt_val_nat ω : ℝ) := by
  let s := {r : ℝ | ∃ S : Finset (Fin 5), knapsack5_feasible S ∧ r = ∑ i ∈ S, knapsack5_principal_val ω i}
  have hmem : (knapsack5_expected_offline_opt_eq_opt_val_nat ω : ℝ) ∈ s := by
    obtain ⟨S, hS, hval⟩ := knapsack5_expected_offline_opt_eq_nat_exists_opt ω
    refine ⟨S, hS, ?_⟩
    rw [knapsack5_expected_offline_opt_eq_sum_val_eq_nat, hval]
  have hub : ∀ r ∈ s, r ≤ (knapsack5_expected_offline_opt_eq_opt_val_nat ω : ℝ) := by
    rintro r ⟨S, hS, rfl⟩
    rw [knapsack5_expected_offline_opt_eq_sum_val_eq_nat]
    exact Nat.cast_le.mpr (knapsack5_expected_offline_opt_eq_nat_le_opt ω S hS)
  have hne : s.Nonempty := ⟨_, hmem⟩
  have hbdd : BddAbove s := ⟨_, hub⟩
  exact le_antisymm (csSup_le hne hub) (le_csSup hbdd hmem)

lemma knapsack5_expected_offline_opt_eq_sum_bool (g : Bool → ℝ) : ∑ x : Bool, g x = g true + g false := by
  have : (Finset.univ : Finset Bool) = {true, false} := Fintype.univ_bool
  rw [this]
  exact Finset.sum_pair (by decide)

lemma knapsack5_expected_offline_opt_eq_sum_bool3 (f : Bool × Bool × Bool → ℝ) :
    ∑ ω : Bool × Bool × Bool, f ω =
      f (true, true, true) + f (true, true, false) +
      f (true, false, true) + f (true, false, false) +
      f (false, true, true) + f (false, true, false) +
      f (false, false, true) + f (false, false, false) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, knapsack5_expected_offline_opt_eq_sum_bool]
  ring

/-- Exact value of the expected offline optimum. -/
theorem knapsack5_expected_offline_opt_eq :
    knapsack5_expected_offline_opt = 1011 / 50 := by
  unfold knapsack5_expected_offline_opt
  simp_rw [knapsack5_expected_offline_opt_eq_sSup_eq]
  rw [knapsack5_expected_offline_opt_eq_sum_bool3]
  unfold knapsack5_prob knapsack5_expected_offline_opt_eq_opt_val_nat
  norm_num
