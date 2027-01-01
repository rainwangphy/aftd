import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem

/-!
# efx_integer_failure_activation

Topic: fair_division   Node: 94d6c89174e9

Provenance: helper lemma. OP-7, IN-3744. Integer step after efx_failure_minimal_integer_grid to obtain simultaneous objections at all positive positions.

Suppose a nonnegative integer table fails complete EFX, but lowering any positive entry by one yields a solution. For each positive entry at row i and good g there is a full assignment giving g to a different row, with all other rows passing, in which i objects to at least one deletion from that holder. Every deletion beating the bundle of i is from this same holder, retains g, beats the payment of i by exactly one and removes a good strictly cheaper for i than g. If g is cheapest among goods with positive value to i, its holder also receives a good worth zero to i.
-/

set_option maxHeartbeats 650000

namespace EfxSupportActivation

open Finset
variable {m : ℕ}

lemma gap (a : Fin m → ℕ) {A D : Finset (Fin m)}
    (h : additive_valuation (fun y => (a y : ℝ)) A <
      additive_valuation (fun y => (a y : ℝ)) D) :
    additive_valuation (fun y => (a y : ℝ)) A + 1 ≤
      additive_valuation (fun y => (a y : ℝ)) D := by
  simp only [additive_valuation, ← Nat.cast_sum, Nat.cast_lt] at h
  have h' : (∑ y ∈ A, a y) + 1 ≤ ∑ y ∈ D, a y := h
  simpa only [additive_valuation, Nat.cast_sum, Nat.cast_add, Nat.cast_one] using
    (Nat.cast_le (α := ℝ)).mpr h'

lemma detect {a : Fin m → ℕ} {w : Fin m → ℝ} {g : Fin m}
    (hd : ∀ S, additive_valuation w S =
      additive_valuation (fun y => (a y : ℝ)) S - (if g ∈ S then 1 else 0))
    {A D : Finset (Fin m)}
    (hp : additive_valuation w D ≤ additive_valuation w A)
    (hb : additive_valuation (fun y => (a y : ℝ)) A <
      additive_valuation (fun y => (a y : ℝ)) D) :
    g ∈ D ∧ additive_valuation (fun y => (a y : ℝ)) D =
      additive_valuation (fun y => (a y : ℝ)) A + 1 := by
  rw [hd D, hd A] at hp
  have hup := hp.trans (sub_le_self _ (show (0 : ℝ) ≤ (if g ∈ A then 1 else 0)
    by split <;> norm_num))
  by_cases h : g ∈ D
  · rw [if_pos h] at hup
    exact ⟨h, le_antisymm (sub_le_iff_le_add.mp hup) (gap a hb)⟩
  · rw [if_neg h, sub_zero] at hup
    exact (hb.not_ge hup).elim

end EfxSupportActivation

theorem efx_integer_failure_activation {n m : ℕ} (u : Fin n → Fin m → ℕ)
    (hno : ¬ ∃ σ, is_efx_goods (fun i x => (u i x : ℝ)) σ)
    (hdec : ∀ i g, 0 < u i g → ∃ σ, is_efx_goods
      (fun r y => ((if r = i ∧ y = g then u r y - 1 else u r y : ℕ) : ℝ)) σ) :
    let v := fun i x => (u i x : ℝ)
    ∀ i g, 0 < u i g → ∃ σ : Fin m → Fin n, σ g ≠ i ∧
      (∀ r, r ≠ i → ∀ j, r ≠ j → ∀ x ∈ bundle_of σ j,
        additive_valuation (v r) ((bundle_of σ j).erase x) ≤
          additive_valuation (v r) (bundle_of σ r)) ∧
      (∃ x ∈ bundle_of σ (σ g), additive_valuation (v i) (bundle_of σ i) <
        additive_valuation (v i) ((bundle_of σ (σ g)).erase x)) ∧
      (∀ j, i ≠ j → ∀ x ∈ bundle_of σ j,
        additive_valuation (v i) (bundle_of σ i) <
          additive_valuation (v i) ((bundle_of σ j).erase x) →
        σ g = j ∧ g ∈ (bundle_of σ j).erase x ∧
          additive_valuation (v i) ((bundle_of σ j).erase x) =
            additive_valuation (v i) (bundle_of σ i) + 1 ∧
          u i x < u i g) ∧
      ((∀ y, 0 < u i y → u i g ≤ u i y) →
        ∃ x ∈ bundle_of σ (σ g), u i x = 0) := by
  intro v i g hg
  obtain ⟨σ, hσ⟩ := hdec i g hg
  let w := fun r y => ((if r = i ∧ y = g then u r y - 1 else u r y : ℕ) : ℝ)
  change is_efx_goods w σ at hσ
  have other (r : Fin n) (hr : r ≠ i) (j : Fin n) (hrj : r ≠ j)
      (x : Fin m) (hx : x ∈ bundle_of σ j) :
      additive_valuation (v r) ((bundle_of σ j).erase x) ≤
        additive_valuation (v r) (bundle_of σ r) := by
    have e : w r = v r := by funext y; simp [w, v, hr]
    simpa only [e] using hσ r j hrj x hx
  have hd (S : Finset (Fin m)) : additive_valuation (w i) S =
      additive_valuation (v i) S - (if g ∈ S then 1 else 0) := by
    have e : w i = fun y => v i y - (if y = g then 1 else 0) := by
      funext y
      by_cases hy : y = g
      · subst y
        have h1 : 1 ≤ u i g := hg
        simp [w, v, Nat.cast_sub h1]
      · simp [w, v, hy]
    rw [e]
    simp [additive_valuation, Finset.sum_sub_distrib]
  have allbad (j : Fin n) (hij : i ≠ j) (x : Fin m) (hx : x ∈ bundle_of σ j)
      (hb : additive_valuation (v i) (bundle_of σ i) <
        additive_valuation (v i) ((bundle_of σ j).erase x)) :
      σ g = j ∧ g ∈ (bundle_of σ j).erase x ∧
        additive_valuation (v i) ((bundle_of σ j).erase x) =
          additive_valuation (v i) (bundle_of σ i) + 1 ∧ u i x < u i g := by
    obtain ⟨hm, he⟩ := EfxSupportActivation.detect (a := u i) hd (hσ i j hij x hx) hb
    have hgj := (Finset.mem_erase.mp hm).2
    refine ⟨(Finset.mem_filter.mp hgj).2, hm, he, ?_⟩
    have hpass : additive_valuation (v i) ((bundle_of σ j).erase g) ≤
        additive_valuation (v i) (bundle_of σ i) := by
      by_contra! hf
      have hkeep := (EfxSupportActivation.detect (a := u i) hd (hσ i j hij g hgj) hf).1
      exact (Finset.mem_erase.mp hkeep).1 rfl
    rw [additive_valuation_erase_of_mem _ _ _ hx] at hb
    rw [additive_valuation_erase_of_mem _ _ _ hgj] at hpass
    have hlt : v i x < v i g := by linarith
    exact (Nat.cast_lt (α := ℝ)).mp hlt
  have fail : ¬ ∀ j, i ≠ j → ∀ x ∈ bundle_of σ j,
      additive_valuation (v i) ((bundle_of σ j).erase x) ≤
        additive_valuation (v i) (bundle_of σ i) := by
    intro hi
    apply hno
    refine ⟨σ, ?_⟩
    intro r
    by_cases hr : r = i
    · subst r; exact hi
    · exact other r hr
  push Not at fail
  obtain ⟨j, hij, x, hx, hb⟩ := fail
  obtain ⟨e, -, -, hlt⟩ := allbad j hij x hx hb
  refine ⟨σ, fun h => hij (h.symm.trans e), other, ?_, allbad, ?_⟩
  · rw [e]
    exact ⟨x, hx, hb⟩
  · intro hmin
    rw [e]
    refine ⟨x, hx, ?_⟩
    by_contra hn
    exact hlt.not_ge (hmin x (Nat.pos_of_ne_zero hn))
