import AFTD.Prelude
import AFTD.Kb.Tcs.PortProj1
import AFTD.Kb.Tcs.PortProj2
import AFTD.Kb.Tcs.EmbedA1c
import AFTD.Kb.Tcs.BellProj

/-!
# two_port_branch_annihilates_bell

Topic: quantum   Node: 22572560c147

Provenance: helper lemma. arXiv:2612.48981 Lemma 2 proof

Let d be a natural number such that 2 ≤ d. Let M be a complex matrix of size (Fin d × Fin d) × (Fin d × Fin d), and let G₁ and G₂ be positive semidefinite complex matrices of size (Fin d × Fin d × Fin d) × (Fin d × Fin d × Fin d). If G₁ + G₂ = embed_a1c d M, G₁ * port_proj_1 d = 0, and G₂ * port_proj_2 d = 0, then M * bell_proj d = 0.
-/

lemma two_port_branch_annihilates_bell_bell_proj_mul_entry (d : ℕ) (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (h_sum : ∀ u₁ a'₂, ∑ k : Fin d, M (u₁, a'₂) (k, k) = 0) :
    M * bell_proj d = 0 := by
  ext ⟨u₁, a'₂⟩ ⟨x, y⟩
  rw [Matrix.mul_apply, Matrix.zero_apply]
  dsimp [bell_proj]
  rw [Fintype.sum_prod_type]
  have h_inner (a : Fin d) :
      (∑ c : Fin d, M (u₁, a'₂) (a, c) * if a = c ∧ x = y then 1 / (d : ℂ) else 0) =
      M (u₁, a'₂) (a, a) * if x = y then 1 / (d : ℂ) else 0 := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hne
      simp [hne.symm]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  simp_rw [h_inner]
  rw [← Finset.sum_mul, h_sum, MulZeroClass.zero_mul]

lemma two_port_branch_annihilates_bell_port_proj_2_isHermitian (d : ℕ) : (port_proj_2 d).IsHermitian := by
  ext ⟨a₁, a₂, c⟩ ⟨a'₁, a'₂, c'⟩
  dsimp [port_proj_2, Matrix.conjTranspose]
  have h1 : starRingEnd ℂ (if a'₂ = c' ∧ a₂ = c then (1 : ℂ) / d else 0) =
      if a₂ = c ∧ a'₂ = c' then (1 : ℂ) / d else 0 := by
    by_cases h : a₂ = c ∧ a'₂ = c'
    · simp [h]
    · have h' : ¬(a'₂ = c' ∧ a₂ = c) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      simp [h, h']
  have h2 : starRingEnd ℂ (if a'₁ = a₁ then (1 : ℂ) else 0) = if a₁ = a'₁ then (1 : ℂ) else 0 := by
    by_cases h : a₁ = a'₁
    · simp [h]
    · simp [h, Ne.symm h]
  rw [map_mul, h1, h2]

lemma two_port_branch_annihilates_bell_embed_port1_zero_of_ne (d : ℕ)
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (u₁ c a'₂ z : Fin d) (hc : c ≠ a'₂) :
    (embed_a1c d M * port_proj_1 d) (u₁, c, c) (z, a'₂, z) = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro w _
  dsimp [embed_a1c, port_proj_1]
  by_cases hw : w.2.1 = a'₂
  · have : ¬(c = w.2.1) := by intro heq; subst hw; exact hc heq
    simp [this]
  · simp [hw]

lemma two_port_branch_annihilates_bell_port2_embed_port1_single_v (d : ℕ)
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (u₁ a'₂ z : Fin d)
    (v : Fin d × Fin d × Fin d) (hv : v ≠ (u₁, a'₂, a'₂)) :
    port_proj_2 d (u₁, z, z) v * (embed_a1c d M * port_proj_1 d) v (z, a'₂, z) = 0 := by
  dsimp [port_proj_2]
  by_cases h1 : u₁ = v.1
  · by_cases h2 : v.2.1 = v.2.2
    · by_cases h3 : v.2.1 = a'₂
      · exfalso; apply hv
        exact Prod.ext h1.symm (Prod.ext h3 (h2.symm.trans h3))
      · have heq : v = (u₁, v.2.1, v.2.1) := Prod.ext h1.symm (Prod.ext rfl h2.symm)
        rw [heq]
        rw [two_port_branch_annihilates_bell_embed_port1_zero_of_ne d M u₁ v.2.1 a'₂ z h3]
        ring
    · simp [h2]
  · simp [h1]

lemma two_port_branch_annihilates_bell_embed_port1_diag (d : ℕ)
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (u₁ a'₂ z : Fin d) :
    (embed_a1c d M * port_proj_1 d) (u₁, a'₂, a'₂) (z, a'₂, z) =
    (1 / (d : ℂ)) * ∑ k : Fin d, M (u₁, a'₂) (k, k) := by
  rw [Matrix.mul_apply]
  dsimp [embed_a1c, port_proj_1]
  rw [Fintype.sum_prod_type]
  have h_inner (k : Fin d) :
      (∑ p : Fin d × Fin d,
        (M (u₁, a'₂) (k, p.2) * if a'₂ = p.1 then 1 else 0) *
        ((if k = p.2 ∧ z = z then 1 / (d : ℂ) else 0) * if p.1 = a'₂ then 1 else 0)) =
      (1 / (d : ℂ)) * M (u₁, a'₂) (k, k) := by
    rw [Fintype.sum_prod_type]
    have h_p1 (p1 : Fin d) :
        (∑ p2 : Fin d,
          (M (u₁, a'₂) (k, p2) * if a'₂ = p1 then 1 else 0) *
          ((if k = p2 ∧ z = z then 1 / (d : ℂ) else 0) * if p1 = a'₂ then 1 else 0)) =
        (if p1 = a'₂ then (1 / (d : ℂ)) * M (u₁, a'₂) (k, k) else 0) := by
      by_cases hp1 : p1 = a'₂
      · simp only [hp1, and_true, ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single k]
        · simp; ring
        · intro p2 _ hne
          have : ¬(k = p2) := hne.symm
          simp [this]
        · intro hk
          exact False.elim (hk (Finset.mem_univ k))
      · simp [hp1]
    have h_p1_sum : (∑ p1 : Fin d, ∑ p2 : Fin d,
        (M (u₁, a'₂) (k, p2) * if a'₂ = p1 then 1 else 0) *
        ((if k = p2 ∧ z = z then 1 / (d : ℂ) else 0) * if p1 = a'₂ then 1 else 0)) =
      ∑ p1 : Fin d, (if p1 = a'₂ then (1 / (d : ℂ)) * M (u₁, a'₂) (k, k) else 0) :=
      Finset.sum_congr rfl (fun p1 _ => h_p1 p1)
    rw [h_p1_sum]
    rw [Finset.sum_eq_single a'₂]
    · simp
    · intro p1 _ hne
      simp [hne]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a'₂))
  have h_total : (∑ k : Fin d, ∑ p : Fin d × Fin d,
      (M (u₁, a'₂) (k, p.2) * if a'₂ = p.1 then 1 else 0) *
      ((if k = p.2 ∧ z = z then 1 / (d : ℂ) else 0) * if p.1 = a'₂ then 1 else 0)) =
    ∑ k : Fin d, (1 / (d : ℂ)) * M (u₁, a'₂) (k, k) :=
    Finset.sum_congr rfl (fun k _ => h_inner k)
  rw [h_total]
  rw [← Finset.mul_sum]

lemma two_port_branch_annihilates_bell_port2_embed_port1_apply (d : ℕ)
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (u₁ a'₂ z : Fin d) :
    (port_proj_2 d * (embed_a1c d M * port_proj_1 d)) (u₁, z, z) (z, a'₂, z) =
    (1 / ((d : ℂ) ^ 2)) * ∑ k : Fin d, M (u₁, a'₂) (k, k) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (u₁, a'₂, a'₂)]
  · have hp2 : port_proj_2 d (u₁, z, z) (u₁, a'₂, a'₂) = 1 / (d : ℂ) := by
      dsimp [port_proj_2]; simp
    rw [hp2, two_port_branch_annihilates_bell_embed_port1_diag]
    ring
  · intro v _ hv
    exact two_port_branch_annihilates_bell_port2_embed_port1_single_v d M u₁ a'₂ z v hv
  · intro hv
    exact False.elim (hv (Finset.mem_univ _))

open scoped ComplexOrder in
/-- Branch effects on two ports annihilating their respective port projectors force M to annihilate the Bell projector. -/
theorem two_port_branch_annihilates_bell (d : ℕ) (hd : 2 ≤ d)
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (G₁ G₂ : Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d × Fin d) ℂ)
    (hG₁_pos : G₁.PosSemidef) (hG₂_pos : G₂.PosSemidef)
    (h_sum : G₁ + G₂ = embed_a1c d M)
    (hG₁_orth : G₁ * port_proj_1 d = 0)
    (hG₂_orth : G₂ * port_proj_2 d = 0) :
    M * bell_proj d = 0 := by
  have _ := hG₁_pos
  have hP₂_herm := two_port_branch_annihilates_bell_port_proj_2_isHermitian d
  have hP₂G₂ : port_proj_2 d * G₂ = 0 := by
    have h1 : (G₂ * port_proj_2 d).conjTranspose = 0 := by
      rw [hG₂_orth, Matrix.conjTranspose_zero]
    rw [Matrix.conjTranspose_mul, hP₂_herm.eq, hG₂_pos.1.eq] at h1
    exact h1
  have h_prod_zero : port_proj_2 d * (embed_a1c d M * port_proj_1 d) = 0 := by
    calc port_proj_2 d * (embed_a1c d M * port_proj_1 d)
      _ = port_proj_2 d * ((G₁ + G₂) * port_proj_1 d) := by rw [← h_sum]
      _ = port_proj_2 d * (G₁ * port_proj_1 d + G₂ * port_proj_1 d) := by rw [Matrix.add_mul]
      _ = port_proj_2 d * (0 + G₂ * port_proj_1 d) := by rw [hG₁_orth]
      _ = port_proj_2 d * (G₂ * port_proj_1 d) := by rw [zero_add]
      _ = (port_proj_2 d * G₂) * port_proj_1 d := by rw [← Matrix.mul_assoc]
      _ = 0 * port_proj_1 d := by rw [hP₂G₂]
      _ = 0 := Matrix.zero_mul _
  have hd_pos : 0 < d := by omega
  have hd_ne : (d : ℂ) ≠ 0 := by
    intro h
    have : (d : ℂ) = ((0 : ℕ) : ℂ) := by rw [h, Nat.cast_zero]
    norm_cast at this
    omega
  have h_coeff_ne : (1 : ℂ) / ((d : ℂ) ^ 2) ≠ 0 := by
    apply one_div_ne_zero
    exact pow_ne_zero 2 hd_ne
  have z : Fin d := ⟨0, hd_pos⟩
  have h_sum_zero (u₁ a'₂ : Fin d) : ∑ k : Fin d, M (u₁, a'₂) (k, k) = 0 := by
    have h_entry := congr_fun (congr_fun h_prod_zero (u₁, z, z)) (z, a'₂, z)
    rw [Matrix.zero_apply] at h_entry
    rw [two_port_branch_annihilates_bell_port2_embed_port1_apply d M u₁ a'₂ z] at h_entry
    cases mul_eq_zero.mp h_entry with
    | inl h => exact False.elim (h_coeff_ne h)
    | inr h => exact h
  exact two_port_branch_annihilates_bell_bell_proj_mul_entry d M h_sum_zero
