import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cycle_power_dyadic_optimal_count_no_middle_island_of_dyadic_neighbourhood

Topic: combinatorics   Node: 3b6522f8fe06

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Reduces the island exclusion needed by simple_graph_equivalence_covering_number_cycle_power_two_pow_even_not_dvd_of_middle_island (hisland) to three statements, without the regular continuation leaves.

Conditional proof of the island exclusion for every exponent j+3 ≥ 4, with D = 2^(j+3), g = 2^j. Hypotheses: (hN) without a count, an island class [0, g) ∪ [3g, 5g) ∪ [7g, D) rooted at p forces every root within 7g of p to have the canonical 2-adic shape (two end blocks of width 2^v at 2-adic valuation v < j of r - p, a union of whole g-blocks when g divides r - p); (hC) in a model with exactly j+4 classes per vertex, that shape makes y(q, b) = x(p + g q, g b) a local exponent-3 model (tight for |q| ≤ 7, exact for -1 ≤ v ≤ 5, covered for v ≤ 5 and v + d ≥ 1, four classes per vertex for 1 ≤ v ≤ 5); (hB) such a local exponent-3 model has no island {0, 3, 4, 7} at root 0. Conclusion: in a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 with j+4 classes at every vertex, no class is the island.
-/

theorem cycle_power_dyadic_optimal_count_no_middle_island_of_dyadic_neighbourhood
    (hN : ∀ j : ℕ, 1 ≤ j → ∀ (x : ℤ → ℕ → Bool),
      (∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
        (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat)) →
      (∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
        (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
          x (v-(a : ℤ)) (a+d) = true) →
      ∀ p : ℤ, (∀ b < 2^(j+3), x p b =
        (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) →
      (∀ v < j, ∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^(v+1) = 2^v →
        ∀ a < 2^(j+3), x r a = (decide (a < 2^v) || decide (2^(j+3) - 2^v ≤ a))) ∧
      (∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^j = 0 →
        ∀ a < 2^(j+3), x r a = x r (2^j * (a / 2^j))))
    (hC : ∀ j : ℕ, 1 ≤ j → ∀ (x : ℤ → ℕ → Bool),
      (∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
        (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat)) →
      (∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
        (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
        ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
          x (v-(a : ℤ)) (a+d) = true) →
      (∀ v : ℤ, (Finset.range (2^(j+3))).sum (fun a =>
        (x (v-(a : ℤ)) a).toNat) = (j+3)+1) →
      ∀ p : ℤ,
      (∀ v < j, ∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^(v+1) = 2^v →
        ∀ a < 2^(j+3), x r a = (decide (a < 2^v) || decide (2^(j+3) - 2^v ≤ a))) →
      (∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^j = 0 →
        ∀ a < 2^(j+3), x r a = x r (2^j * (a / 2^j))) →
      ∀ y : ℤ → ℕ → Bool, (∀ q b, y q b = x (p + 2^j * q) (2^j * b)) →
      (∀ q : ℤ, -7 ≤ q → q ≤ 7 → cycle_power_dyadic_class_weight 3 (y q) =
        (Finset.range 8).sum (fun a => (y q a).toNat)) ∧
      (∀ i < 3, ∀ v : ℤ, -1 ≤ v → v ≤ 5 → (Finset.range (2^i)).sum (fun a =>
        (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+8-2^i)).toNat) = 1) ∧
      (∀ d : ℕ, 1 ≤ d → d < 8 → ∀ v : ℤ, 1 ≤ v + d → v ≤ 5 →
        ∃ a : ℕ, a < 8-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true) ∧
      (∀ v : ℤ, 1 ≤ v → v ≤ 5 →
        (Finset.range 8).sum (fun a => (y (v-(a : ℤ)) a).toNat) = 4))
    (hB : ∀ y : ℤ → ℕ → Bool,
      (∀ q : ℤ, -7 ≤ q → q ≤ 7 → cycle_power_dyadic_class_weight 3 (y q) =
        (Finset.range 8).sum (fun a => (y q a).toNat)) →
      (∀ i < 3, ∀ v : ℤ, -1 ≤ v → v ≤ 5 → (Finset.range (2^i)).sum (fun a =>
        (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+8-2^i)).toNat) = 1) →
      (∀ d : ℕ, 1 ≤ d → d < 8 → ∀ v : ℤ, 1 ≤ v + d → v ≤ 5 →
        ∃ a : ℕ, a < 8-d ∧ y (v-(a : ℤ)) a = true ∧ y (v-(a : ℤ)) (a+d) = true) →
      (∀ v : ℤ, 1 ≤ v → v ≤ 5 →
        (Finset.range 8).sum (fun a => (y (v-(a : ℤ)) a).toNat) = 4) →
      ¬ ∀ b < 8, y 0 b = (decide (b = 0) || decide (b = 3) || decide (b = 4) || decide (b = 7)))
    (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hcount : ∀ v : ℤ, (Finset.range (2^(j+3))).sum (fun a =>
      (x (v-(a : ℤ)) a).toNat) = (j+3)+1) :
    ∀ p : ℤ, ¬ ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)) := by
  intro p hI
  obtain ⟨h1, h2⟩ := hN j hj x htight hexact hcover p hI
  obtain ⟨c1, c2, c3, c4⟩ := hC j hj x htight hexact hcover hcount p h1 h2
    (fun q b => x (p + 2^j * q) (2^j * b)) (fun _ _ => rfl)
  apply hB _ c1 c2 c3 c4
  intro b hb
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 2^j := ⟨_, rfl⟩
  have hGpos : 0 < G := by rw [hG]; positivity
  have e3 : (2:ℕ)^(j+3) = 8*G := by rw [hG, pow_succ, pow_succ, pow_succ]; ring
  show x (p + 2^j * 0) (2^j * b) = _
  rw [show (p + 2^j * 0 : ℤ) = p by ring, hI (2^j*b) (by rw [e3, ← hG]; nlinarith)]
  rw [← hG, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  interval_cases b <;> omega
