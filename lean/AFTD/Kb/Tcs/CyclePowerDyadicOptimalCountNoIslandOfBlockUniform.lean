import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicBlockNeighbourhoodCompressThree
import AFTD.Kb.Tcs.CyclePowerThreeLocalModelNoIsland
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cycle_power_dyadic_optimal_count_no_island_of_block_uniform

Topic: combinatorics   Node: d335719e0020

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-02); no claim about the open problem itself.

Let j ≥ 1. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (D = 2^(j+3), g = 2^j; x r a says that the class rooted at r contains offset a) with exactly j+4 classes through every vertex, if every root r with |r - p| ≤ 7g and g dividing r - p carries a union of whole g-blocks (x r a = x r (g·⌊a/g⌋) for a < D), then the class rooted at p is not the island [0, g) ∪ [3g, 5g) ∪ [7g, D).
-/

theorem cycle_power_dyadic_optimal_count_no_island_of_block_uniform (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (hcount : ∀ v : ℤ, (Finset.range (2^(j+3))).sum (fun a =>
      (x (v-(a : ℤ)) a).toNat) = (j+3)+1)
    (p : ℤ)
    (hblock : (∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^j = 0 →
        ∀ a < 2^(j+3), x r a = x r (2^j * (a / 2^j)))) :
    ¬ ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)) := by
  intro hI
  obtain ⟨c1, c2, c3, c4⟩ := cycle_power_dyadic_block_neighbourhood_compress_three j hj x htight hexact hcover hcount p hblock
    (fun q b => x (p + 2^j * q) (2^j * b)) (fun _ _ => rfl)
  apply cycle_power_three_local_model_no_island _ c1 c2 c3 c4
  intro b hb
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 2^j := ⟨_, rfl⟩
  have hGpos : 0 < G := by rw [hG]; positivity
  have e3 : (2:ℕ)^(j+3) = 8*G := by rw [hG, pow_succ, pow_succ, pow_succ]; ring
  show x (p + 2^j * 0) (2^j * b) = _
  rw [show (p + 2^j * 0 : ℤ) = p by ring, hI (2^j*b) (by rw [e3, ← hG]; nlinarith)]
  rw [← hG, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  interval_cases b <;> omega
