import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# sum_moment_congruence_of_equidistributed

Topic: elementary_number_theory   Node: f41827f68f9f

Provenance: helper lemma. arXiv:2612.39290, Section 13.1

Let α be a type with [Fintype α], m a positive natural number with 0 < m, g : α → ℤ a function to integers, and c : ℕ. If for all i in Finset.range m, the cardinality of the filter on Finset.univ of elements x with g x ≡ (i : ℤ) [ZMOD m] equals c, then for any function f : ℤ → ℤ satisfying that x ≡ y [ZMOD m] implies f x ≡ f y [ZMOD m], the sum ∑ x : α, f (g x) is congruent modulo m in ℤ (using [ZMOD m]) to (c : ℤ) * ∑ i ∈ Finset.range m, f (i : ℤ).
-/

/-- Moment sum over an equidistributed statistic modulo m. -/
theorem sum_moment_congruence_of_equidistributed {α : Type*} [Fintype α]
    (m : ℕ) (hm : 0 < m) (g : α → ℤ) (c : ℕ)
    (h_equi : ∀ i ∈ Finset.range m, (Finset.univ.filter (fun x => g x ≡ (i : ℤ) [ZMOD m])).card = c)
    (f : ℤ → ℤ) (hf : ∀ x y : ℤ, x ≡ y [ZMOD m] → f x ≡ f y [ZMOD m]) :
    ∑ x : α, f (g x) ≡ (c : ℤ) * ∑ i ∈ Finset.range m, f (i : ℤ) [ZMOD m] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [Finset.mul_sum]
  let k : α → ℕ := fun x => (g x % (m : ℤ)).toNat
  have hm_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  have hk : ∀ x ∈ Finset.univ, k x ∈ Finset.range m := by
    intro x _
    have h_mod_lt : g x % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos (g x) hm_pos
    rw [Finset.mem_range, ← Int.toNat_natCast m]
    exact (Int.toNat_lt_toNat hm_pos).mpr h_mod_lt
  rw [← Finset.sum_fiberwise_of_maps_to hk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have h_fiber : ∀ x, k x = i ↔ g x ≡ (i : ℤ) [ZMOD (m : ℤ)] := by
    intro x
    dsimp [k]
    have h_mod_ge : 0 ≤ g x % (m : ℤ) := Int.emod_nonneg (g x) (ne_of_gt hm_pos)
    have hi_mod : (i : ℤ) % (m : ℤ) = (i : ℤ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hi)
    rw [Int.ModEq, hi_mod]
    constructor
    · intro h
      rw [← h]
      exact (Int.toNat_of_nonneg h_mod_ge).symm
    · intro h
      rw [h]
      exact Int.toNat_natCast i
  have h_filter : (Finset.univ.filter (fun x => k x = i)) =
      (Finset.univ.filter (fun x => g x ≡ (i : ℤ) [ZMOD m])) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h_fiber x
  have h_card : (Finset.univ.filter (fun x => k x = i)).card = c := by
    rw [h_filter]
    exact h_equi i (Finset.mem_range.mpr hi)
  have h_sum : ∑ x ∈ Finset.univ.filter (fun x => k x = i), (f (g x) : ZMod m) =
      ∑ x ∈ Finset.univ.filter (fun x => k x = i), (f (i : ℤ) : ZMod m) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_filter] at hx
    have hgx : g x ≡ (i : ℤ) [ZMOD m] := (h_fiber x).mp hx.2
    have hfgx : f (g x) ≡ f (i : ℤ) [ZMOD m] := hf (g x) (i : ℤ) hgx
    exact (ZMod.intCast_eq_intCast_iff (f (g x)) (f (i : ℤ)) m).mpr hfgx
  rw [h_sum, Finset.sum_const, nsmul_eq_mul, h_card]
