import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxThreeWitnessCompletionFailure
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoodsNatCastIff

/-!
# efx_disjoint_witness_one_deletion_failure

Topic: fair_division   Node: 2c72c7c27952

Provenance: original. Related work: OP-7, IN-3640. Test of the exact comparisons in arXiv:2612.45371 Theorem 9(i) when requiring two disjoint witnesses in four rows. The nine-good profile of efx_three_witness_completion_failure extends Table 3 of arXiv:2002.05119.

For every real α less than one there are strictly positive real additive item values for four agents on nine goods with distinct subset sums in each row, disjoint bundles X leaving exactly one good unused, and a good x in X(3). Each row strictly prefers her bundle to every one-good deletion of every other bundle. Agent 0 strictly prefers her own bundle to X(3) and strictly prefers X(3) to every one-good deletion from X(1) or X(2). Agent 2 strictly prefers her own bundle to X(1), and strictly prefers X(1) to every one-good deletion from X(0) or X(3) deleting a good other than x. In row 2 the value of X(1) is strictly between α times the value of X(3) with x erased and the value of X(3) with x erased. A complete EFX allocation exists, but in every complete EFX allocation agent 3 gets strictly less than her value for X(3).
-/

set_option maxHeartbeats 1700000
set_option maxRecDepth 3000
namespace EfxNear
open EfxGate Finset

def high (i : Fin 4) (g : Fin 9) : ℕ :=
  if i = 2 ∧ (g = 4 ∨ g = 5 ∨ g = 7) then 1 else 0
def countH (i : Fin 4) (S : Finset (Fin 9)) := ∑ g ∈ S, high i g
noncomputable def price (L : ℝ) (i : Fin 4) (g : Fin 9) := u i g + L * high i g
lemma expand (L : ℝ) (i : Fin 4) (S : Finset (Fin 9)) :
    additive_valuation (price L i) S = (t i S : ℝ) + L * (countH i S : ℝ) := by
  simp [additive_valuation,price,EfxGate.u,EfxGate.t,countH,sum_add_distrib,mul_sum]
lemma band (S : Finset (Fin 9)) :
    90 * countH 2 S ≤ a 2 S ∧ a 2 S ≤ 90 * countH 2 S + 47 := by
  let b := fun g => v 2 g - 90 * high 2 g
  have eq : ∀ g, v 2 g = 90 * high 2 g + b g := by decide
  have small : ∑ g ∈ S, b g ≤ 47 :=
    (sum_le_sum_of_subset (subset_univ S)).trans (by decide)
  unfold a countH
  rw [sum_congr (rfl : S = S) (fun g _ => eq g),sum_add_distrib,← mul_sum]
  omega
lemma strict {L : ℝ} (hL : 0 ≤ L) (i : Fin 4) {S T : Finset (Fin 9)}
    (h : t i S < t i T) :
    additive_valuation (price L i) S < additive_valuation (price L i) T := by
  have c : countH i S ≤ countH i T := by
    by_cases hi : i = 2
    · subst i
      have le := lower 2 (EfxGate.lt 2 S T h).le
      have := (band S).1
      have := (band T).2
      omega
    simp [countH,high,hi]
  rw [expand,expand]
  exact add_lt_add_of_lt_of_le (by exact_mod_cast h) (mul_le_mul_of_nonneg_left (by exact_mod_cast c) hL)
lemma same {L : ℝ} (hL : 0 ≤ L) (σ : Fin 9 → Fin 4) :
    is_efx_goods (price L) σ ↔ is_efx_goods u σ := by
  constructor
  · intro h i j ne g hg
    by_contra! bad
    rw [EfxGate.val,EfxGate.val,Nat.cast_lt] at bad
    exact not_lt_of_ge (h i j ne g hg) (strict hL i bad)
  intro h i j ne g hg
  have b := h i j ne g hg
  rcases lt_or_eq_of_le b with b|b
  · rw [EfxGate.val,EfxGate.val,Nat.cast_lt] at b
    exact (strict hL i b).le
  rw [inj i b]
end EfxNear
open EfxGate EfxNear

theorem efx_disjoint_witness_one_deletion_failure (α : ℝ) (ha : α < 1) :
    ∃ (w : Fin 4 → Fin 9 → ℝ) (X : Fin 4 → Finset (Fin 9)) (x : Fin 9),
      (∀ i g, 0 < w i g) ∧ (∀ i, Function.Injective (additive_valuation (w i))) ∧
      is_partial_allocation X ∧ (∃ z, ∀ g, (∀ i, g ∉ X i) ↔ g = z) ∧
      (∀ i j, i ≠ j → ∀ g ∈ X j, additive_valuation (w i) ((X j).erase g) <
        additive_valuation (w i) (X i)) ∧
      additive_valuation (w 0) (X 3) < additive_valuation (w 0) (X 0) ∧
      (∀ j, j ≠ 0 → j ≠ 3 → ∀ g ∈ X j, additive_valuation (w 0) ((X j).erase g) <
        additive_valuation (w 0) (X 3)) ∧
      additive_valuation (w 2) (X 1) < additive_valuation (w 2) (X 2) ∧
      (∀ j, j ≠ 2 → j ≠ 1 → ∀ g ∈ X j, g ≠ x →
        additive_valuation (w 2) ((X j).erase g) < additive_valuation (w 2) (X 1)) ∧
      x ∈ X 3 ∧
      α * additive_valuation (w 2) ((X 3).erase x) < additive_valuation (w 2) (X 1) ∧
      additive_valuation (w 2) (X 1) < additive_valuation (w 2) ((X 3).erase x) ∧
      (∃ σ, is_efx_goods w σ) ∧
      ∀ σ, is_efx_goods w σ →
        additive_valuation (w 3) (bundle_of σ 3) < additive_valuation (w 3) (X 3) := by
  let L := (101504 : ℝ) / (1 - α)
  have pos : 0 < 1 - α := sub_pos.mpr ha
  have hL : 0 ≤ L := by unfold L; positivity
  have scale : (1 - α) * L = 101504 := by
    exact mul_div_cancel₀ _ pos.ne'
  refine ⟨price L,Y0,8,?_,?_,?_,⟨6,?_⟩,?_,strict hL 0 (by decide),?_,
    strict hL 2 (by decide),?_,by decide,?_,strict hL 2 (by decide),?_,?_⟩
  · intro i g
    have posw : ∀ i g, 0 < w i g := by decide
    exact add_pos_of_pos_of_nonneg (by unfold EfxGate.u;exact_mod_cast posw i g)
      (mul_nonneg hL (Nat.cast_nonneg _))
  · intro i S T eq
    apply inj i
    rw [EfxGate.val,EfxGate.val]
    apply congrArg Nat.cast
    exact le_antisymm (le_of_not_gt (fun h => not_lt_of_ge eq.le (strict hL i h)))
      (le_of_not_gt (fun h => not_lt_of_ge eq.ge (strict hL i h)))
  · unfold is_partial_allocation
    decide
  · decide
  · have e : ∀ i j, i ≠ j → ∀ g ∈ Y0 j, t i ((Y0 j).erase g) < t i (Y0 i) := by decide
    exact fun i j ne g hg => strict hL i (e i j ne g hg)
  · have e : ∀ j, j ≠ 0 → j ≠ 3 → ∀ g ∈ Y0 j, t 0 ((Y0 j).erase g) < t 0 (Y0 3) := by decide
    exact fun j a b g hg => strict hL 0 (e j a b g hg)
  · have e : ∀ j, j ≠ 2 → j ≠ 1 → ∀ g ∈ Y0 j, g ≠ 8 →
        t 2 ((Y0 j).erase g) < t 2 (Y0 1) := by decide
    exact fun j a b g hg ne => strict hL 2 (e j a b g hg ne)
  · rw [expand,expand,show t 2 ((Y0 3).erase 8) = 101504 by decide,
        show t 2 (Y0 1) = 94225 by decide,show countH 2 ((Y0 3).erase 8) = 1 by decide,
        show countH 2 (Y0 1) = 1 by decide]
    push_cast
    linarith
  · refine ⟨![(2 : Fin 4),1,1,1,1,2,0,0,3],(same hL _).mpr ?_⟩
    unfold EfxGate.u
    rw [is_efx_goods_nat_cast_iff]
    decide
  intro σ h
  have lo := forced_loss σ ((same hL σ).mp h)
  rw [EfxGate.val,EfxGate.val,Nat.cast_lt] at lo
  exact strict hL 3 lo
