import AFTD.Prelude
import AFTD.Kb.Tcs.FintypeUniformExpectation
import AFTD.Kb.Tcs.FintypeUniformInner
import AFTD.Kb.Tcs.IsProbDensity
import AFTD.Kb.Tcs.ExpProbDensity

/-!
# max_entropy_duality_identity

Topic: combinatorics   Node: e9b6c11f133f

Provenance: helper lemma. arXiv:2612.03344 Lemma 8

Let $\varphi$ be a probability density on a finite non-empty set $G$, and let $\pi = e^h / \mathbb{E}[e^h]$ be the exponential density of $h: G \to \mathbb{R}$. Then $\langle \varphi - \pi, h \rangle = \mathbb{E}[\varphi \log \pi] - \mathbb{E}[\pi \log \pi]$.
-/

/-- Duality identity expressing the inner product with h as a difference of cross-entropy and entropy. -/
theorem max_entropy_duality_identity
    {G : Type*} [Fintype G] [Nonempty G]
    (φ : G → ℝ) (hφ : is_prob_density φ) (h : G → ℝ) :
    let π := exp_prob_density (G := G) h
    fintype_uniform_inner (φ - π) h =
      fintype_uniform_expectation (fun x => φ x * Real.log (π x)) -
      fintype_uniform_expectation (fun x => π x * Real.log (π x)) := by
  dsimp only
  -- Notation: N = |G| as a real, S = ∑ exp(h), Z = E[exp h] = S/N, P = π.
  set N : ℝ := (Fintype.card G : ℝ) with hNdef
  set S : ℝ := ∑ y, Real.exp (h y) with hSdef
  set Z : ℝ := S / N with hZdef
  set P : G → ℝ := exp_prob_density (G := G) h with hPdef
  have hNpos : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  have hNne : N ≠ 0 := ne_of_gt hNpos
  have hSpos : 0 < S := by
    rw [hSdef]
    exact Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty
  have hSne : S ≠ 0 := ne_of_gt hSpos
  have hZpos : 0 < Z := by rw [hZdef]; exact div_pos hSpos hNpos
  -- Unfold the uniform expectation into `(∑ f)/N`.
  have hE : ∀ f : G → ℝ, fintype_uniform_expectation f = (∑ x, f x) / N := by
    intro f
    rw [fintype_uniform_expectation, ← hNdef]
  -- `π` is the exponential density with denominator `Z`.
  have hZval : Z = fintype_uniform_expectation (fun y => Real.exp (h y)) := by
    rw [hE, hZdef, hSdef]
  have hPval : ∀ x, P x = Real.exp (h x) / Z := by
    intro x
    rw [hPdef, exp_prob_density, ← hZval]
  -- Hence `log π = h - log Z`.
  have hlog : ∀ x, Real.log (P x) = h x - Real.log Z := by
    intro x
    rw [hPval x, Real.log_div (Real.exp_ne_zero (h x)) (ne_of_gt hZpos), Real.log_exp]
  -- Both densities sum to `N`: `∑ π = N` ...
  have hsumP : ∑ x, P x = N := by
    have h1 : ∑ x, P x = ∑ x, Real.exp (h x) / Z :=
      Finset.sum_congr rfl (fun x _ => hPval x)
    rw [h1, ← Finset.sum_div, hZdef, ← hSdef]
    field_simp
  -- ... and `∑ φ = N`.
  have hsumφ : ∑ x, φ x = N := by
    have h2 : (∑ x, φ x) / N = 1 := by
      rw [← hE]
      exact hφ.2
    rw [div_eq_iff hNne] at h2
    simpa using h2
  -- Pointwise key identity: `(φ - π) h = φ log π - π log π + (φ - π) log Z`.
  have hpt : ∀ x, (φ x - P x) * h x =
      φ x * Real.log (P x) - P x * Real.log (P x) + (φ x - P x) * Real.log Z := by
    intro x
    rw [hlog x]
    ring
  -- Summing it, the last term dies because `∑ φ = ∑ π`.
  have hnum : ∑ x, (φ x - P x) * h x =
      ∑ x, φ x * Real.log (P x) - ∑ x, P x * Real.log (P x) := by
    calc ∑ x, (φ x - P x) * h x
        = ∑ x, (φ x * Real.log (P x) - P x * Real.log (P x) + (φ x - P x) * Real.log Z) :=
          Finset.sum_congr rfl (fun x _ => hpt x)
      _ = ∑ x, (φ x * Real.log (P x) - P x * Real.log (P x))
            + ∑ x, (φ x - P x) * Real.log Z :=
          Finset.sum_add_distrib
      _ = (∑ x, φ x * Real.log (P x) - ∑ x, P x * Real.log (P x))
            + (∑ x, φ x - ∑ x, P x) * Real.log Z := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
      _ = ∑ x, φ x * Real.log (P x) - ∑ x, P x * Real.log (P x) := by
          rw [hsumφ, hsumP]; ring
  rw [fintype_uniform_inner, hE (fun x => (φ - P) x * h x),
    hE (fun x => φ x * Real.log (P x)), hE (fun x => P x * Real.log (P x)), ← sub_div]
  simp only [Pi.sub_apply]
  rw [hnum]
