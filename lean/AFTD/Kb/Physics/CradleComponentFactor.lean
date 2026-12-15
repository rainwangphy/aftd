import AFTD.Prelude

/-!
# cradle_component_factor

Topic: classical_mechanics   Node: 4181ce14d761

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For real A,c,a,h with c,a positive, h between zero and one half, and |A/c−a| ≤ h a, both A ≤ (1+2h)c a and c a ≤ (1+2h)A.
-/

theorem cradle_component_factor {A c a h : ℝ}
    (pc : 0 < c) (pa : 0 < a) (ph : 0 ≤ h) (small : h ≤ 1/2)
    (diff : |A/c - a| ≤ h*a) :
    A ≤ (1+2*h)*(c*a) ∧ c*a ≤ (1+2*h)*A := by
  have hbounds := abs_le.mp diff
  have hca_pos : 0 < c * a := mul_pos pc pa
  constructor
  · have h1 : A/c ≤ (1 + h) * a := by linarith [hbounds.2]
    have h2 : A ≤ (1 + h) * (c * a) := by
      have h := mul_le_mul_of_nonneg_right h1 (le_of_lt pc)
      field_simp at h
      linarith [h]
    have h3 : (1 + h) * (c * a) ≤ (1 + 2*h) * (c * a) := by
      have hle : 1 + h ≤ 1 + 2*h := by linarith
      exact mul_le_mul_of_nonneg_right hle (le_of_lt hca_pos)
    linarith
  · have h1 : (1 - h) * a ≤ A/c := by linarith [hbounds.1]
    have h2 : (1 - h) * (c * a) ≤ A := by
      have h := mul_le_mul_of_nonneg_right h1 (le_of_lt pc)
      field_simp at h
      linarith [h]
    have hprod : 1 ≤ (1 + 2*h) * (1 - h) := by nlinarith
    have hmul : (1 + 2*h) * ((1 - h) * (c * a)) ≤ (1 + 2*h) * A := by
      exact mul_le_mul_of_nonneg_left h2 (by linarith)
    have hca_le : c * a ≤ (1 + 2*h) * ((1 - h) * (c * a)) := by
      have h := mul_le_mul_of_nonneg_right hprod (le_of_lt hca_pos)
      nlinarith [h]
    linarith
