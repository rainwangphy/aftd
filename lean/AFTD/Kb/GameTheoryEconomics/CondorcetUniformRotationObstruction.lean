import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_uniform_rotation_obstruction

Topic: social_choice   Node: e5f33de15d04

Provenance: helper lemma. OP-4157, IN-2587. Independent adaptive rank test for the local response approach to https://hexagonmath.org/pdf/2611.00898v1. Experiment 74448 checks equally spaced unary iterates after the mixed diagrams in 74445.

In a chain of 4k ranks consider four columns obtained by cyclically adding zero, k, 2k and 3k to the first. Any response that uses every rank exactly n times can strictly beat all four on at most (k−1)n voters. A deterministic unary shift by one rank generates all four columns by iteration.
-/

lemma condorcet_uniform_rotation_obstruction_shift (k : ℕ) (x : Fin (4 * k)) :
    ∃ i : Fin 4, 3 * k ≤ (x.val + i.val * k) % (4 * k) := by
  have hx := x.isLt
  by_cases h0 : x.val < k
  · use ⟨3, by omega⟩
    have : (x.val + 3 * k) < 4 * k := by omega
    rw [Nat.mod_eq_of_lt this]
    omega
  · by_cases h1 : x.val < 2 * k
    · use ⟨2, by omega⟩
      have : (x.val + 2 * k) < 4 * k := by omega
      rw [Nat.mod_eq_of_lt this]
      omega
    · by_cases h2 : x.val < 3 * k
      · use ⟨1, by omega⟩
        have : (x.val + 1 * k) < 4 * k := by omega
        rw [Nat.mod_eq_of_lt this]
        omega
      · use ⟨0, by omega⟩
        have : (x.val + 0 * k) < 4 * k := by omega
        rw [Nat.mod_eq_of_lt this]
        omega

theorem condorcet_uniform_rotation_obstruction {X : Type} [Fintype X]
    (k : ℕ) (hk : 0 < k) (v w : X → Fin (4*k)) (n : ℕ)
    (uniform : ∀ i : Fin (4*k), (Finset.univ.filter (fun u => w u = i)).card = n) :
    (Finset.univ.filter (fun u =>
      ∀ i : Fin 4, ((v u).val + i.val*k) % (4*k) < (w u).val)).card ≤ (k-1)*n := by
  classical
  let a : Fin (4 * k) := ⟨3 * k, by omega⟩
  let T : Finset (Fin (4 * k)) := Finset.Ioi a
  let S : Finset X := Finset.univ.filter (fun u =>
      ∀ i : Fin 4, ((v u).val + i.val*k) % (4*k) < (w u).val)
  have hST : S ⊆ Finset.biUnion T (fun j => Finset.univ.filter (fun u => w u = j)) := by
    intro u hu
    have hu' : ∀ i : Fin 4, ((v u).val + i.val*k) % (4*k) < (w u).val := by
      have := Finset.mem_filter.mp hu
      exact this.2
    obtain ⟨i, hi⟩ := condorcet_uniform_rotation_obstruction_shift k (v u)
    have hu'' := hu' i
    have hw : 3 * k < (w u).val := by omega
    rw [Finset.mem_biUnion]
    refine ⟨w u, ?_, ?_⟩
    · rw [Finset.mem_Ioi]
      exact hw
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl⟩
  have hcard_le := Finset.card_le_card hST
  have h_biUnion : (Finset.biUnion T (fun j => Finset.univ.filter (fun u => w u = j))).card ≤
      ∑ j ∈ T, (Finset.univ.filter (fun u => w u = j)).card := Finset.card_biUnion_le
  have h_card_T : T.card = k - 1 := by
    have h := Fin.card_Ioi a
    have ha : (a : ℕ) = 3 * k := rfl
    change (Finset.Ioi a).card = k - 1
    omega
  have hsum : ∑ j ∈ T, (Finset.univ.filter (fun u => w u = j)).card = (k - 1) * n := by
    have h1 : ∀ j ∈ T, (Finset.univ.filter (fun u => w u = j)).card = n := fun j _ => uniform j
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_const]
    rw [h_card_T, smul_eq_mul]
  change S.card ≤ (k - 1) * n
  omega
