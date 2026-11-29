import AFTD.Prelude
import AFTD.Kb.Tcs.Op2130ProjectedConditionalMeans
import AFTD.Kb.Tcs.Op2130SelectedVariationLe
import AFTD.Kb.Tcs.Op2130VariationProjectionReduction
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op2130_conditional_projection_lower_bound

Topic: online_algorithms   Node: 733dbcc5c088

Provenance: helper lemma. OP-2130, conditioning and ignoring dummy fair coins

After a fixed tape prefix, if a real-valued outcome depends only on a strictly ordered selection of later coins, then its full-tape conditional-mean quadratic variation is at least the selected-coin variation of the induced function.
-/

-- no helpers

theorem op2130_conditional_projection_lower_bound (T m t0 : ℕ) (hm : m ≤ T) (ht0 : t0 ≤ T) (idx : Fin m → Fin T) (hinc : StrictMono idx) (hafter : ∀ i, t0 ≤ (idx i).val) (f : (Fin T → Bool) → ℝ) (g : (Fin m → Bool) → ℝ) (r : Fin T → Bool) (hproj : ∀ s : Fin T → Bool, (∀ i : Fin T, i.val < t0 → s i = r i) → f s = g (fun i => s (idx i))) : let Q : ℕ → (Fin T → Bool) → ℝ := fun t a => (∑ b : Fin T → Bool, if ∀ i : Fin T, i.val < t → b i = a i then f b else 0) / (2 : ℝ) ^ (T-t); let R : ℕ → (Fin m → Bool) → ℝ := fun t a => (∑ b : Fin m → Bool, if ∀ i : Fin m, i.val < t → b i = a i then g b else 0) / (2 : ℝ) ^ (m-t); (∑ t ∈ Finset.range m, (R (t+1) (fun i => r (idx i)) - R t (fun i => r (idx i))) ^ 2) ≤ ∑ t ∈ Finset.range T, (Q (t+1) r - Q t r) ^ 2 := by
  intro Q R
  exact op2130_variation_projection_reduction T m idx hinc.injective (fun t => Q t r)
    (fun t => R t (fun i => r (idx i)))
    (fun j => op2130_projected_conditional_means T m t0 ht0 idx hinc hafter f g r hproj j)
