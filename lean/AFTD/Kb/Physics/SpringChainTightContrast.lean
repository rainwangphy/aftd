import AFTD.Prelude
import AFTD.Kb.Physics.CradleTightWavePhase
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual

/-!
# spring_chain_tight_contrast

Topic: classical_mechanics   Node: 723b14f0ca92

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three and the central quadratic segment.

For the tight quadratic profile and any positive scale s the component contrast is at most 40000. Adapt CradleSegment.ratios, using n/100≤bᵢ≤2n from CradleTight.bonds and the same monotonicity argument on the left half.
-/

theorem spring_chain_tight_contrast {n : ℕ} {B s : ℝ} {b d : ℕ → ℝ}
    (pn : 10^21 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000) (ps : 0 < s)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (f : CradleSegment.Profile n b d) :
    spring_chain_contrast (n:=n) (fun i => d i.val^2)
      (fun i => (s*CradleSegment.edge b d i.val)^2) ≤ 40000 := by
  have pn1 : 1 ≤ n := by omega
  have P : 0 < b 1 := c.p 1 (by omega) (by omega)
  let A : ℝ := 2 * (n : ℝ)
  let C : ℝ := b 1
  have b1_ge : (n : ℝ) / 100 ≤ C := (CradleTight.bonds pn pb sb c g 1 (by omega) (by omega)).1
  have n_pos : 0 < (n : ℝ) := by positivity
  have C_pos : 0 < C := P
  have A_pos : 0 < A := by positivity
  have hA_le : A ≤ 200 * C := by linarith
  have h_sq : A^2 ≤ 40000 * C^2 := by
    have h1 : A^2 ≤ (200 * C)^2 := sq_le_sq' (by linarith) hA_le
    have h2 : (200 * C)^2 = 40000 * C^2 := by ring
    linarith
  have top : ∀ (i : ℕ), i < n → b (2 * i + 1) ≤ A := by
    intro i hi
    exact (CradleTight.bonds pn pb sb c g (2 * i + 1) (by omega) (by omega)).2.1
  have r : ∀ (j : ℕ), 2 * j ≤ n → d j ≤ d 0 ∧ d 0 * C ≤ d j * A := by
    intro j hj
    have lj := CradleSegment.left pn1 c g f j hj
    refine ⟨lj.1, ?_⟩
    have hjn : j < n := by omega
    have b_le := top j hjn
    have dj_pos : 0 ≤ d j := le_of_lt (f.pos j (by omega))
    calc d 0 * C ≤ CradleSegment.edge b d j := lj.2
    _ = d j * b (2 * j + 1) := rfl
    _ ≤ d j * A := mul_le_mul_of_nonneg_left b_le dj_pos
  have m : ∀ (i : ℕ), i ≤ n → d i ≤ d 0 ∧ d 0 * C ≤ d i * A := by
    intro i hi
    by_cases h : 2 * i ≤ n
    · exact r i h
    · have hrev : 2 * (n - i) ≤ n := by omega
      have r_ni := r (n - i) hrev
      rw [← f.rev i hi]
      exact r_ni
  have k : ∀ (i : ℕ), i < n → d 0 * C ≤ CradleSegment.edge b d i ∧ CradleSegment.edge b d i ≤ d 0 * A := by
    intro i hi
    constructor
    · by_cases h : 2 * i ≤ n
      · exact (CradleSegment.left pn1 c g f i h).2
      · rw [← CradleSegment.rev_edge c g f i hi]
        have hrev : 2 * (n - 1 - i) ≤ n := by omega
        exact (CradleSegment.left pn1 c g f (n - 1 - i) hrev).2
    · have mi := m i (by omega)
      have bi_pos : 0 ≤ b (2 * i + 1) := by
        have := c.p (2 * i + 1) (by omega) (by omega)
        linarith
      have d0_pos : 0 ≤ d 0 := le_of_lt (f.pos 0 (by omega))
      calc CradleSegment.edge b d i = d i * b (2 * i + 1) := rfl
      _ ≤ d 0 * b (2 * i + 1) := mul_le_mul_of_nonneg_right mi.1 bi_pos
      _ ≤ d 0 * A := mul_le_mul_of_nonneg_left (top i hi) d0_pos
  have hm : ∀ i : Fin (n + 1), 0 < d i.val^2 := by
    intro i
    exact pow_pos (f.pos i.val (by omega)) 2
  have hk : ∀ i : Fin n, 0 < (s * CradleSegment.edge b d i.val)^2 := by
    intro i
    have d_pos := f.pos i.val (by omega)
    have b_pos := c.p (2 * i.val + 1) (by omega) (by omega)
    have e_pos : 0 < CradleSegment.edge b d i.val := mul_pos d_pos b_pos
    exact pow_pos (mul_pos ps e_pos) 2
  rw [spring_chain_contrast_le_iff _ _ hm hk 40000]
  constructor
  · intro i j
    have mi := m i.val (by omega)
    have mj := m j.val (by omega)
    have di_pos : 0 ≤ d i.val := le_of_lt (f.pos i.val (by omega))
    have dj_pos : 0 ≤ d j.val := le_of_lt (f.pos j.val (by omega))
    have h1 : d i.val * C ≤ d j.val * A := by
      calc d i.val * C ≤ d 0 * C := mul_le_mul_of_nonneg_right mi.1 (le_of_lt C_pos)
      _ ≤ d j.val * A := mj.2
    have h2 : (d i.val * C)^2 ≤ (d j.val * A)^2 :=
      sq_le_sq' (by linarith [mul_nonneg di_pos (le_of_lt C_pos)]) h1
    have h3 : (d i.val)^2 * C^2 ≤ (d j.val)^2 * A^2 := by
      ring_nf at h2 ⊢
      exact h2
    have h4 : (d j.val)^2 * A^2 ≤ 40000 * (d j.val)^2 * C^2 := by
      calc (d j.val)^2 * A^2 ≤ (d j.val)^2 * (40000 * C^2) :=
        mul_le_mul_of_nonneg_left h_sq (by positivity)
      _ = 40000 * (d j.val)^2 * C^2 := by ring
    have h5 : (d i.val)^2 * C^2 ≤ (40000 * (d j.val)^2) * C^2 := by
      linarith
    have C2_pos : 0 < C^2 := pow_pos C_pos 2
    exact (mul_le_mul_iff_of_pos_right C2_pos).mp h5
  · intro i j
    have ki := k i.val i.isLt
    have kj := k j.val j.isLt
    have d0_pos : 0 ≤ d 0 := le_of_lt (f.pos 0 (by omega))
    have ei_pos : 0 ≤ CradleSegment.edge b d i.val := by
      calc 0 ≤ d 0 * C := mul_nonneg d0_pos (le_of_lt C_pos)
      _ ≤ CradleSegment.edge b d i.val := ki.1
    have ej_pos : 0 ≤ CradleSegment.edge b d j.val := by
      calc 0 ≤ d 0 * C := mul_nonneg d0_pos (le_of_lt C_pos)
      _ ≤ CradleSegment.edge b d j.val := kj.1
    have h1 : CradleSegment.edge b d i.val * C ≤ CradleSegment.edge b d j.val * A := by
      calc CradleSegment.edge b d i.val * C ≤ (d 0 * A) * C :=
        mul_le_mul_of_nonneg_right ki.2 (le_of_lt C_pos)
      _ = (d 0 * C) * A := by ring
      _ ≤ CradleSegment.edge b d j.val * A :=
        mul_le_mul_of_nonneg_right kj.1 (le_of_lt A_pos)
    have h2 : (CradleSegment.edge b d i.val * C)^2 ≤ (CradleSegment.edge b d j.val * A)^2 :=
      sq_le_sq' (by linarith [mul_nonneg ei_pos (le_of_lt C_pos)]) h1
    have h3 : (CradleSegment.edge b d i.val)^2 * C^2 ≤ (CradleSegment.edge b d j.val)^2 * A^2 := by
      ring_nf at h2 ⊢
      exact h2
    have h4 : (CradleSegment.edge b d j.val)^2 * A^2 ≤ 40000 * (CradleSegment.edge b d j.val)^2 * C^2 := by
      calc (CradleSegment.edge b d j.val)^2 * A^2 ≤ (CradleSegment.edge b d j.val)^2 * (40000 * C^2) :=
        mul_le_mul_of_nonneg_left h_sq (by positivity)
      _ = 40000 * (CradleSegment.edge b d j.val)^2 * C^2 := by ring
    have h5 : (CradleSegment.edge b d i.val)^2 * C^2 ≤ (40000 * (CradleSegment.edge b d j.val)^2) * C^2 := by
      linarith
    have C2_pos : 0 < C^2 := pow_pos C_pos 2
    have h_edge : (CradleSegment.edge b d i.val)^2 ≤ 40000 * (CradleSegment.edge b d j.val)^2 :=
      (mul_le_mul_iff_of_pos_right C2_pos).mp h5
    calc (s * CradleSegment.edge b d i.val)^2 = s^2 * (CradleSegment.edge b d i.val)^2 := mul_pow s _ 2
    _ ≤ s^2 * (40000 * (CradleSegment.edge b d j.val)^2) :=
      mul_le_mul_of_nonneg_left h_edge (by positivity)
    _ = 40000 * (s * CradleSegment.edge b d j.val)^2 := by
      ring_nf
