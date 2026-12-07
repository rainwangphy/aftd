import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2TightDiagonalContraction

/-!
# ks2_lift_distinct_outers

Topic: np_completeness   Node: c694a4856cbb

Provenance: helper lemma. Original two-copy rotation reduction for OP-2182, arXiv:2611.27740, Section 4. The proof uses the precise scaled-rational frame encoding.

Take any indexed family of nonzero complex vectors and distinct integer labels at least 3. In the direct sum of two copies of the coordinate space, rotate the two copies of each vector by its rational orthogonal two-by-two matrix. All doubled vectors have pairwise distinct outer products. Adding the two diagonal blocks recovers the original outer product. Its first diagonal block then determines the square of the first rotation coefficient, identifying both the original index and the member of the pair.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable def ks2_lift_coords {D : Type*} (a b : ℚ) (v : D → ℂ) : D ⊕ D → ℂ :=
  Sum.elim (fun j => (a:ℂ)*v j) (fun j => (b:ℂ)*v j)

theorem ks2_lift_coords_outer {D : Type*} (a b : ℚ) (v : D → ℂ) :
    ks2_vouter (ks2_lift_coords a b v) = Matrix.fromBlocks
      (((a:ℂ)^2) • ks2_vouter v) (((a:ℂ)*(b:ℂ)) • ks2_vouter v)
      (((a:ℂ)*(b:ℂ)) • ks2_vouter v) (((b:ℂ)^2) • ks2_vouter v) := by
  ext i j
  cases i <;> cases j <;>
    simp [ks2_vouter, ks2_lift_coords, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul] <;> ring

def ks2_rotation_cos (k : ℕ) : ℚ := ((k:ℚ)^2-1)/((k:ℚ)^2+1)

def ks2_rotation_sin (k : ℕ) : ℚ := (2*(k:ℚ))/((k:ℚ)^2+1)

def ks2_rotation_x (k : ℕ) (b : Bool) : ℚ :=
  if b then -ks2_rotation_sin k else ks2_rotation_cos k

def ks2_rotation_y (k : ℕ) (b : Bool) : ℚ :=
  if b then ks2_rotation_cos k else ks2_rotation_sin k

noncomputable def ks2_rotated {D : Type*} (k : ℕ) (e : Bool) (v : D → ℂ) :=
  ks2_lift_coords (ks2_rotation_x k e) (ks2_rotation_y k e) v

theorem ks2_rotation_unit (k : ℕ) :
    ks2_rotation_cos k ^ 2 + ks2_rotation_sin k ^ 2 = 1 := by
  unfold ks2_rotation_cos ks2_rotation_sin
  field_simp
  ring

theorem ks2_rotation_xy_unit (k : ℕ) (e : Bool) :
    ks2_rotation_x k e ^ 2 + ks2_rotation_y k e ^ 2 = 1 := by
  cases e <;> simpa [ks2_rotation_x, ks2_rotation_y, add_comm] using ks2_rotation_unit k

theorem ks2_lift_partial_trace {D : Type*} (k : ℕ) (e : Bool) (v : D → ℂ) :
    (ks2_vouter (ks2_rotated k e v)).toBlocks₁₁ +
      (ks2_vouter (ks2_rotated k e v)).toBlocks₂₂ = ks2_vouter v := by
  have h : (ks2_rotation_x k e : ℂ)^2 + (ks2_rotation_y k e : ℂ)^2 = 1 := by
    exact_mod_cast ks2_rotation_xy_unit k e
  simp only [ks2_rotated, ks2_lift_coords_outer, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₂₂, ← add_smul, h, one_smul]

theorem ks2_rotation_cos_injective : Function.Injective ks2_rotation_cos := by
  intro i j hij
  unfold ks2_rotation_cos at hij
  rw [div_eq_div_iff (by positivity) (by positivity)] at hij
  have h : (i:ℚ)^2 = (j:ℚ)^2 := by nlinarith
  exact_mod_cast (sq_eq_sq₀ (by positivity) (by positivity)).mp h

theorem ks2_rotation_cos_range (k : ℕ) (hk : 3 ≤ k) :
    3/4 < ks2_rotation_cos k ∧ ks2_rotation_cos k ≤ 1 := by
  have h : (3:ℚ) ≤ k := by exact_mod_cast hk
  have hd : 0 < (k:ℚ)^2+1 := by positivity
  unfold ks2_rotation_cos
  constructor
  · apply (lt_div_iff₀ hd).2
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (k:ℚ)+3 by positivity)]
  · apply (div_le_iff₀ hd).2
    linarith

theorem ks2_rotation_sin_inj {i j : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j)
    (h : ks2_rotation_sin i = ks2_rotation_sin j) : i = j := by
  have h1 := ks2_rotation_unit i
  have h2 := ks2_rotation_unit j
  rw [h] at h1
  apply ks2_rotation_cos_injective
  apply (sq_eq_sq₀ (by linarith [(ks2_rotation_cos_range i hi).1]) (by linarith [(ks2_rotation_cos_range j hj).1])).mp
  linarith

theorem ks2_rotation_sin_range (k : ℕ) (hk : 3 ≤ k) :
    0 < ks2_rotation_sin k ∧ ks2_rotation_sin k < 3/4 ∧
      ks2_rotation_sin k ≤ 2/(k:ℚ) := by
  have h : (3:ℚ) ≤ k := by exact_mod_cast hk
  have hk' : (0:ℚ) < k := by linarith
  have hd : 0 < (k:ℚ)^2+1 := by positivity
  unfold ks2_rotation_sin
  refine ⟨by positivity, (div_lt_iff₀ hd).2 ?_, (div_le_div_iff₀ hd hk').2 ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (k:ℚ) - 2 by linarith)]
  · nlinarith

theorem ks2_rotation_x_sq_inj {k l : ℕ} (hk : 3 ≤ k) (hl : 3 ≤ l) (b e : Bool)
    (h : ks2_rotation_x k b ^ 2 = ks2_rotation_x l e ^ 2) : k = l ∧ b = e := by
  have ck := (ks2_rotation_cos_range k hk).1
  have cl := (ks2_rotation_cos_range l hl).1
  obtain ⟨sk, sk', _⟩ := ks2_rotation_sin_range k hk
  obtain ⟨sl, sl', _⟩ := ks2_rotation_sin_range l hl
  cases b <;> cases e <;> simp [ks2_rotation_x] at h ⊢
  · exact ks2_rotation_cos_injective ((sq_eq_sq₀ (by linarith) (by linarith)).mp h)
  · linarith [(sq_eq_sq₀ (by linarith : 0 ≤ ks2_rotation_cos k) sl.le).mp h]
  · linarith [(sq_eq_sq₀ sk.le (by linarith : 0 ≤ ks2_rotation_cos l)).mp h]
  · exact ks2_rotation_sin_inj hk hl ((sq_eq_sq₀ sk.le sl.le).mp h)

theorem ks2_lift_distinct_outers {n d : ℕ} (k : Fin n → ℕ) (hk : Function.Injective k)
    (hk3 : ∀ i, 3 ≤ k i) (v : Fin n → Fin d → ℂ) (hv : ∀ i, v i ≠ 0) :
    Function.Injective (fun p : Fin n × Bool => ks2_vouter (ks2_rotated (k p.1) p.2 (v p.1))) := by
  rintro ⟨i,b⟩ ⟨j,e⟩ h
  change ks2_vouter (ks2_rotated (k i) b (v i)) = ks2_vouter (ks2_rotated (k j) e (v j)) at h
  have hp : ks2_vouter (v i) = ks2_vouter (v j) := by
    rw [← ks2_lift_partial_trace (k i) b, h, ks2_lift_partial_trace]
  have hB := congrArg Matrix.toBlocks₁₁ h
  simp only [ks2_rotated, ks2_lift_coords_outer, Matrix.toBlocks_fromBlocks₁₁] at hB
  rw [← hp] at hB
  obtain ⟨r, hr⟩ := Function.ne_iff.mp (hv i)
  have hn : ks2_vouter (v i) r r ≠ 0 := by
    change v i r * star (v i r) ≠ 0
    exact mul_ne_zero hr (by simpa using hr)
  have hsc := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M r r) hB
  change ((ks2_rotation_x (k i) b : ℂ)^2) * _ = ((ks2_rotation_x (k j) e : ℂ)^2) * _ at hsc
  have hq : ks2_rotation_x (k i) b ^ 2 = ks2_rotation_x (k j) e ^ 2 := by
    exact_mod_cast (mul_right_cancel₀ hn hsc)
  obtain ⟨h1,h2⟩ := ks2_rotation_x_sq_inj (hk3 i) (hk3 j) b e hq
  exact Prod.ext (hk h1) h2
