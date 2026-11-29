import AFTD.Prelude
import AFTD.Kb.Tcs.TrifferentIsBad

/-!
# trifferent_error

Topic: information   Node: 5549eb21c42e

Provenance: formalization of a published result. Source: arXiv:2611.33212, Section 2.1

For an implicit natural number $n$ and a measure $\mu$ on $\mathrm{Fin}\,n \to \mathrm{Fin}\,3$, `trifferent_error` $\mu$ is the real number $(\mu.\mathrm{prod}\,(\mu.\mathrm{prod}\,\mu)).\mathrm{real}\,\{t \mid \mathrm{trifferent\_is\_bad}\,t.1\,t.2.1\,t.2.2\}$, the value in $\mathbb{R}$ assigned by the right-associative product measure $\mu \times (\mu \times \mu)$ to the set of triples $(x, y, z)$ satisfying `trifferent_is_bad` $x\ y\ z$.
-/

/-- The error E_n(μ) of a probability distribution μ on ternary words is the probability that three independent samples form a bad triple. -/
noncomputable def trifferent_error {n : ℕ} (μ : MeasureTheory.Measure (Fin n → Fin 3)) : ℝ := (μ.prod (μ.prod μ)).real {t | trifferent_is_bad t.1 t.2.1 t.2.2}
