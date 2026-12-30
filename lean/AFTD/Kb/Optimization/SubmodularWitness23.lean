import AFTD.Prelude

/-!
# submodular_witness23

Topic: submodular   Node: d8cae3af2703

Provenance: helper lemma. step towards submodular_sign_sweep_approximation_ratio_upper_bound

The concrete 23-element witness function f(S) = |S ∩ {0,1,2}| + (3/10)·|S ∩ {3,…,22}| − (3/20)·|S ∩ {0,1,2}|·|S ∩ {3,…,22}|.
-/

/-- Two-type witness function on 23 elements with 3 A-items and 20 B-items. -/
noncomputable def submodular_witness23 (S : Finset (Fin 23)) : ℝ := ((S.filter (fun i : Fin 23 => (i : ℕ) < 3)).card : ℝ)
    + (3 / 10) * ((S.filter (fun i : Fin 23 => 3 ≤ (i : ℕ))).card : ℝ)
    - (3 / 20) * ((S.filter (fun i : Fin 23 => (i : ℕ) < 3)).card : ℝ)
        * ((S.filter (fun i : Fin 23 => 3 ≤ (i : ℕ))).card : ℝ)
