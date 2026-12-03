import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCoverSchedulable

/-!
# pinwheel_cover_threshold

Topic: algorithms   Node: 9a8c0484e2df

Provenance: formalization of a published result. Source: Aarav Jalan, A Sharp Density Threshold for Pinwheel Covering with Three Distinct Periods, §§1–2 and Conjecture 8.1, https://arxiv.org/html/2612.00099v1.

For a natural k, take the real infimum of all real D with the following property. For every natural m and function a : Fin m → ℕ positive at each i, if the image of a has cardinality at most k and the sum over i : Fin m of the real reciprocal of a i is at least D, then pinwheel_cover_schedulable a holds.
-/

noncomputable def pinwheel_cover_threshold (k : ℕ) : ℝ := sInf {D : ℝ | ∀ (m : ℕ) (a : Fin m → ℕ), (∀ i, 0 < a i) →
    (Finset.univ.image a).card ≤ k → D ≤ ∑ i, (1 / (a i : ℝ)) →
    pinwheel_cover_schedulable a}
