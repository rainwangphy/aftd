import AFTD.Prelude
import AFTD.Kb.Tcs.IsSphericalMomentDesign

/-!
# op3853_doubled_design

Topic: combinatorics   Node: 99fef1b4fdb0

Provenance: helper lemma. Helper for antipodal_distance_potential_projective_rigidity (OP-3853), an antipodal extension of the distance potential bound in arXiv:2612.17520 §4.4. This proof uses the AFTD OP-3583 radial transport technique of 2026-12-17.

Suppose v is a finite list of real unit vectors, all choices of signs are injective, and the paired power sums on v and −v are independent of the unit test vector through order p. Then appending the negatives gives a spherical moment design of strength 2⌊p/2⌋+1.
-/

theorem op3853_doubled_design {d p N : ℕ}
    (v : Fin N → EuclideanSpace ℝ (Fin d)) (hv : ∀ i, ‖v i‖ = 1)
    (hinj : ∀ w : Fin N → EuclideanSpace ℝ (Fin d),
      (∀ i, w i = v i ∨ w i = -v i) → Function.Injective w)
    (hm : ∀ k : ℕ, 1 ≤ k → k ≤ p → ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖x‖ = 1 → ‖y‖ = 1 →
      (∑ i, ((inner ℝ x (v i)) ^ k + (inner ℝ x (-v i)) ^ k)) =
        ∑ i, ((inner ℝ y (v i)) ^ k + (inner ℝ y (-v i)) ^ k)) :
    is_spherical_moment_design (2*(p/2)+1) (Fin.append v (fun i => -v i)) := by
  refine ⟨Fin.append_injective_iff.mpr ⟨hinj v (fun _ => Or.inl rfl),
    hinj _ (fun _ => Or.inr rfl), ?_⟩, ?_, ?_⟩
  · intro i j h
    by_cases he : i = j
    · subst j
      have ht := congrArg (inner ℝ (v i)) h
      rw [inner_neg_right, real_inner_self_eq_norm_sq, hv i] at ht
      norm_num at ht
    let w := fun k : Fin N => if k = j then -v k else v k
    have hw : Function.Injective w := hinj w (by intro k; unfold w; split <;> simp)
    exact he (hw (by simpa [w, he] using h))
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, hv]
    · rw [Fin.append_right, norm_neg, hv]
  · intro k hk hk' x y hx hy
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← Finset.sum_add_distrib]
    by_cases hkp : k ≤ p
    · exact hm k hk hkp x y hx hy
    have ho : Odd k := ⟨p/2, by omega⟩
    simp [inner_neg_right, ho.neg_pow]
