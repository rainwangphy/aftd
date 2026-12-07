import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056FourPrefixSixSystematicCode
import AFTD.Kb.Tcs.Op1056SystematicBlockedFibre
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op1056_fourth_prefix_two_lift_obstruction

Topic: combinatorics   Node: 3056de2c6771

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2; consequence of op1056_four_prefix_six_systematic_code and op1056_systematic_blocked_fibre.

For a nondecreasing six-term sequence a of alphabet sizes at least two, suppose the recursive inequality fails at index 3, a(4) is at least M=a(0)+a(1)+a(2)+a(3)-3, and a(5) is at least 2M-1. Then the third power of the product of the six complete graphs is not well-covered.
-/

lemma op1056_fourth_prefix_two_lift_obstruction_hammingDist_fin_eq {n : ℕ} {a : Fin n → ℕ}
    (u v : (i : Fin n) → Fin (a i)) (f g : Fin n → ℕ)
    (h : ∀ i, (u i).val = f i) (k : ∀ i, (v i).val = g i) :
    hammingDist u v = hammingDist f g := by
  dsimp [hammingDist]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [not_iff_not]
  constructor
  · intro h_eq; rw [← h i, ← k i, h_eq]
  · intro h_eq; ext; rw [h i, k i, h_eq]

def op1056_fourth_prefix_two_lift_obstruction_I : Finset (Fin 6) := Finset.Iio (3 : Fin 6)

def op1056_fourth_prefix_two_lift_obstruction_toTriple (a : Fin 6 → ℕ)
    (x : (i : op1056_fourth_prefix_two_lift_obstruction_I) → Fin (a i.val)) :
    Fin (a 0) × Fin (a 1) × Fin (a 2) :=
  (x ⟨0, by decide⟩, x ⟨1, by decide⟩, x ⟨2, by decide⟩)

lemma op1056_fourth_prefix_two_lift_obstruction_I_cases
    (i : op1056_fourth_prefix_two_lift_obstruction_I) :
    i = ⟨(0 : Fin 6), by decide⟩ ∨ i = ⟨(1 : Fin 6), by decide⟩ ∨ i = ⟨(2 : Fin 6), by decide⟩ := by
  have h : (i : Fin 6) < 3 := Finset.mem_Iio.mp i.property
  have hv : (i : Fin 6).val < 3 := h
  rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | h
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · have : (i : Fin 6).val = 0 := by omega
      left; apply Subtype.ext; ext; exact this
    · have : (i : Fin 6).val = 1 := by omega
      right; left; apply Subtype.ext; ext; exact this
  · have : (i : Fin 6).val = 2 := by omega
    right; right; apply Subtype.ext; ext; exact this

lemma op1056_fourth_prefix_two_lift_obstruction_toTriple_injective (a : Fin 6 → ℕ) :
    Function.Injective (op1056_fourth_prefix_two_lift_obstruction_toTriple a) := by
  intro x y h
  obtain ⟨h0, h12⟩ := Prod.mk.inj h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h12
  funext i
  rcases op1056_fourth_prefix_two_lift_obstruction_I_cases i with rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2

theorem op1056_fourth_prefix_two_lift_obstruction (a : Fin 6 → ℕ)
    (ha : ∀ i, 2 ≤ a i) (mono : Monotone a)
    (fail : a 3 ≤ (a 0-1)+(a 1-1)+(a 2-1))
    (h4 : a 0+a 1+a 2+a 3-3 ≤ a 4)
    (h5 : 2*(a 0+a 1+a 2+a 3-3)-1 ≤ a 5) :
    ¬simple_graph_is_well_covered
      (simple_graph_power (cartesian_product_complete_graphs a) 3) := by
  classical
  have h0 : 2 ≤ a 0 := ha 0
  have hab : a 0 ≤ a 1 := mono (by decide)
  have hbc : a 1 ≤ a 2 := mono (by decide)
  have hcd : a 2 ≤ a 3 := mono (by decide)
  have hfail_lt : a 3 < a 0 + a 1 + a 2 - 2 := by
    have := ha 0; have := ha 1; have := ha 2; omega
  obtain ⟨F_code, hF_prop, hsep_code⟩ :=
    op1056_four_prefix_six_systematic_code (a 0) (a 1) (a 2) (a 3) h0 hab hbc hcd hfail_lt
  have h_bd (t : Fin (a 0) × Fin (a 1) × Fin (a 2)) (i : Fin 6) : F_code t i < a i := by
    obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5⟩ := hF_prop t
    fin_cases i
    · change F_code t 0 < a 0; rw [hf0]; exact t.1.isLt
    · change F_code t 1 < a 1; rw [hf1]; exact t.2.1.isLt
    · change F_code t 2 < a 2; rw [hf2]; exact t.2.2.isLt
    · change F_code t 3 < a 3; exact hf3
    · change F_code t 4 < a 4; exact hf4.trans_le h4
    · change F_code t 5 < a 5; exact hf5.trans_le h5
  let F (x : (i : op1056_fourth_prefix_two_lift_obstruction_I) → Fin (a i.val)) (i : Fin 6) : Fin (a i) :=
    ⟨F_code (op1056_fourth_prefix_two_lift_obstruction_toTriple a x) i,
     h_bd (op1056_fourth_prefix_two_lift_obstruction_toTriple a x) i⟩
  have hF (x : (i : op1056_fourth_prefix_two_lift_obstruction_I) → Fin (a i.val))
      (i : op1056_fourth_prefix_two_lift_obstruction_I) : F x i.val = x i := by
    ext
    obtain ⟨hf0, hf1, hf2, -⟩ :=
      hF_prop (op1056_fourth_prefix_two_lift_obstruction_toTriple a x)
    rcases op1056_fourth_prefix_two_lift_obstruction_I_cases i with rfl | rfl | rfl
    · exact hf0
    · exact hf1
    · exact hf2
  have hsep (x y : (i : op1056_fourth_prefix_two_lift_obstruction_I) → Fin (a i.val)) (hne : x ≠ y) :
      6 - op1056_fourth_prefix_two_lift_obstruction_I.card < hammingDist (F x) (F y) := by
    have hI_card : op1056_fourth_prefix_two_lift_obstruction_I.card = 3 := by decide
    rw [hI_card]
    have hne_t : op1056_fourth_prefix_two_lift_obstruction_toTriple a x ≠
                 op1056_fourth_prefix_two_lift_obstruction_toTriple a y :=
      fun h => hne (op1056_fourth_prefix_two_lift_obstruction_toTriple_injective a h)
    have hdist_code := hsep_code (op1056_fourth_prefix_two_lift_obstruction_toTriple a x)
                                 (op1056_fourth_prefix_two_lift_obstruction_toTriple a y) hne_t
    have heq_dist : hammingDist (F x) (F y) =
        hammingDist (F_code (op1056_fourth_prefix_two_lift_obstruction_toTriple a x))
                    (F_code (op1056_fourth_prefix_two_lift_obstruction_toTriple a y)) :=
      op1056_fourth_prefix_two_lift_obstruction_hammingDist_fin_eq (F x) (F y)
        (F_code (op1056_fourth_prefix_two_lift_obstruction_toTriple a x))
        (F_code (op1056_fourth_prefix_two_lift_obstruction_toTriple a y))
        (fun _ => rfl) (fun _ => rfl)
    rw [heq_dist]
    exact hdist_code
  have hI_card : op1056_fourth_prefix_two_lift_obstruction_I.card = 3 := by decide
  have h_fail_sum : a 3 ≤ ∑ i ∈ op1056_fourth_prefix_two_lift_obstruction_I, (a i - 1) := by
    have hI : op1056_fourth_prefix_two_lift_obstruction_I = {0, 1, 2} := by decide
    rw [hI]
    rw [Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2} : Finset (Fin 6)))]
    rw [Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2} : Finset (Fin 6)))]
    rw [Finset.sum_singleton]
    omega
  have res := op1056_systematic_blocked_fibre 6 a ha
    op1056_fourth_prefix_two_lift_obstruction_I (3 : Fin 6) (by decide)
    (fun i hi => mono (by simp only [op1056_fourth_prefix_two_lift_obstruction_I, Finset.mem_Iio, not_lt] at hi; exact hi))
    h_fail_sum F hF hsep
  rw [hI_card] at res
  exact res
