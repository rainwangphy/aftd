import AFTD.Prelude
import AFTD.Kb.Tcs.DifferenceSetNewFamily
import AFTD.Kb.Tcs.DifferenceSetShiftDividesOfInjectiveMod
import AFTD.Kb.Tcs.IsDifferenceSetMultiplier
import AFTD.Kb.Tcs.DifferenceSetSumsetShiftCancel

/-!
# difference_set_new_family_multiplier_congruence

Topic: combinatorics   Node: 8f2a3ae8339f

Provenance: formalization of a published result. Source: arXiv:2612.07668 Theorem 11

Let p be a prime, r ≥ 2, t ≥ 2, and M > 0. Let R be a nonempty finite subset of ZMod ((t - 1) * (t + 1) * M) on which reduction modulo M is injective. Let f : Fin t → (Fin r → ZMod p) →ₗ[ZMod p] ZMod p be a family of linear forms with pairwise distinct kernels that are all surjective, and let c : Fin t → ZMod p. Then every multiplier s of the difference set difference_set_new_family R f c satisfies (t : ℤ) + 1 ∣ s - 1.
-/

open Classical

lemma difference_set_new_family_multiplier_congruence_s_ne_zero
    {p r t M : ℕ} [Fact (Nat.Prime p)] [NeZero M]
    (hr : 2 ≤ r)
    (s : ℤ)
    (hcop : s.natAbs.Coprime (Fintype.card ((Fin r → ZMod p) × ZMod ((t + 1) * M)))) :
    (s : ZMod p) ≠ 0 := by
  have hp : Nat.Prime p := Fact.out
  have hdvd : p ∣ Fintype.card ((Fin r → ZMod p) × ZMod ((t + 1) * M)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have : p ∣ p ^ r := dvd_pow_self p (by omega)
    exact dvd_mul_of_dvd_left this _
  have hcop2 : Nat.Coprime s.natAbs p := Nat.Coprime.coprime_dvd_right hdvd hcop
  intro hs0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hs0
  have hdvd3 : p ∣ s.natAbs := Int.natCast_dvd.mp hs0
  have : p ∣ Nat.gcd s.natAbs p := Nat.dvd_gcd hdvd3 dvd_rfl
  rw [hcop2] at this
  exact Nat.Prime.not_dvd_one hp this

lemma difference_set_new_family_multiplier_congruence_j_eq_of_step
    {p r t M : ℕ} [Fact (Nat.Prime p)] [NeZero M]
    (R : Finset (ZMod ((t - 1) * (t + 1) * M)))
    (hinj : ∀ i₁ ∈ R, ∀ i₂ ∈ R, (i₁.val : ZMod M) = (i₂.val : ZMod M) → i₁ = i₂)
    (f : Fin t → (Fin r → ZMod p) →ₗ[ZMod p] ZMod p)
    (hf_distinct : ∀ j₁ j₂ : Fin t, LinearMap.ker (f j₁) = LinearMap.ker (f j₂) → j₁ = j₂)
    (hf_surj : ∀ j : Fin t, Function.Surjective (f j))
    (c : Fin t → ZMod p)
    (s : ℤ)
    (hs_ne : (s : ZMod p) ≠ 0)
    (g : (Fin r → ZMod p) × ZMod ((t + 1) * M))
    (h_step : ∀ x, (∃ d ∈ difference_set_new_family R f c, s • d = x) ↔ (∃ d ∈ difference_set_new_family R f c, d + g = x))
    (d d' : (Fin r → ZMod p) × ZMod ((t + 1) * M))
    (hrel : s • d = d' + g)
    (i : ZMod ((t - 1) * (t + 1) * M)) (hi : i ∈ R) (j : Fin t)
    (h_d_eq : d.2 = (i.val : ZMod ((t + 1) * M)) + ((j.val + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M)))
    (h_d_f : f j d.1 = (i.val : ZMod p) + c j)
    (i' : ZMod ((t - 1) * (t + 1) * M)) (hi' : i' ∈ R) (j' : Fin t)
    (h_d'_eq : d'.2 = (i'.val : ZMod ((t + 1) * M)) + ((j'.val + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M)))
    (h_d'_f : f j' d'.1 = (i'.val : ZMod p) + c j') :
    j = j' := by
  have h_ker_le : LinearMap.ker (f j) ≤ LinearMap.ker (f j') := by
    intro v hv
    rw [LinearMap.mem_ker] at hv
    let dv : (Fin r → ZMod p) × ZMod ((t + 1) * M) := (d.1 + v, d.2)
    have hdv_mem : dv ∈ difference_set_new_family R f c := by
      dsimp [difference_set_new_family]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨i, hi, j, h_d_eq, ?_⟩
      rw [map_add, h_d_f, hv, add_zero]
    have hsdv_mem : ∃ d'' ∈ difference_set_new_family R f c, d'' + g = s • dv := by
      rw [← h_step (s • dv)]
      exact ⟨dv, hdv_mem, rfl⟩
    rcases hsdv_mem with ⟨d'', hd'', hd''_eq⟩
    have hd''_eq_symm : s • dv = d'' + g := hd''_eq.symm
    have hd''_2 : d''.2 = d'.2 := by
      have : (s • dv).2 = d''.2 + g.2 := congrArg Prod.snd hd''_eq_symm
      have h1 : (s • dv).2 = (s • d).2 := rfl
      have h2 : (s • d).2 = d'.2 + g.2 := congrArg Prod.snd hrel
      rw [h1, h2] at this
      exact add_right_cancel this.symm
    dsimp [difference_set_new_family] at hd''
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd''
    rcases hd'' with ⟨i'', hi'', j'', hd''_2_eq, hd''_1_eq⟩
    rw [hd''_2, h_d'_eq] at hd''_2_eq
    have hdvd : M ∣ (t + 1) * M := dvd_mul_left M (t + 1)
    have hmod : (ZMod.castHom hdvd (ZMod M))
        ((i''.val : ZMod ((t + 1) * M)) + ((j''.val + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M))) =
        (ZMod.castHom hdvd (ZMod M))
        ((i'.val : ZMod ((t + 1) * M)) + ((j'.val + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M))) := by
      rw [hd''_2_eq]
    simp only [map_add, map_mul] at hmod
    have hM0 : (ZMod.castHom hdvd (ZMod M)) (M : ZMod ((t + 1) * M)) = 0 := by simp
    rw [hM0, mul_zero, add_zero, mul_zero, add_zero] at hmod
    change (ZMod.cast (i''.val : ZMod ((t + 1) * M)) : ZMod M) = (ZMod.cast (i'.val : ZMod ((t + 1) * M)) : ZMod M) at hmod
    rw [ZMod.cast_natCast hdvd, ZMod.cast_natCast hdvd] at hmod
    have hi''_eq : i'' = i' := hinj i'' hi'' i' hi' hmod
    rw [hi''_eq] at hd''_2_eq
    have hsub : ((j''.val + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M)) =
        ((j'.val + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M)) := by
      exact add_left_cancel hd''_2_eq.symm
    have h1 : (((j''.val + 1) * M : ℕ) : ZMod ((t + 1) * M)) = (((j'.val + 1) * M : ℕ) : ZMod ((t + 1) * M)) := by
      exact_mod_cast hsub
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    have hMpos : 0 < M := NeZero.pos M
    have hlt1 : (j''.val + 1) * M < (t + 1) * M := by
      apply Nat.mul_lt_mul_of_pos_right _ hMpos
      exact Nat.add_lt_add_right j''.isLt 1
    have hlt2 : (j'.val + 1) * M < (t + 1) * M := by
      apply Nat.mul_lt_mul_of_pos_right _ hMpos
      exact Nat.add_lt_add_right j'.isLt 1
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
    have h2 : j''.val + 1 = j'.val + 1 := Nat.eq_of_mul_eq_mul_right hMpos h1
    have hj''_eq : j'' = j' := by ext; omega
    have hd''_1 : d''.1 = d'.1 + s • v := by
      have : (s • dv).1 = d''.1 + g.1 := congrArg Prod.fst hd''_eq_symm
      have hrel1 : (s • d).1 = d'.1 + g.1 := congrArg Prod.fst hrel
      have hdv1 : (s • dv).1 = (s • d).1 + s • v := by
        change s • (d.1 + v) = s • d.1 + s • v
        exact smul_add s d.1 v
      rw [hdv1, hrel1] at this
      have hcancel : d''.1 + g.1 = (d'.1 + s • v) + g.1 := by
        calc d''.1 + g.1 = d'.1 + g.1 + s • v := this.symm
        _ = (d'.1 + s • v) + g.1 := by abel
      exact add_right_cancel hcancel
    rw [hi''_eq, hj''_eq] at hd''_1_eq
    rw [hd''_1, map_add] at hd''_1_eq
    have hsv : f j' (s • v) = (s : ZMod p) * f j' v := by
      have : s • v = (s : ZMod p) • v := by ext k; simp
      rw [this, LinearMap.map_smul, smul_eq_mul]
    rw [hsv, h_d'_f] at hd''_1_eq
    have : (s : ZMod p) * f j' v = 0 := by
      linear_combination hd''_1_eq
    cases mul_eq_zero.mp this with
    | inl h => exact False.elim (hs_ne h)
    | inr h => exact LinearMap.mem_ker.mpr h
  have h_ker_eq : LinearMap.ker (f j) = LinearMap.ker (f j') := by
    apply le_antisymm h_ker_le
    intro x hx
    by_contra hnot
    have hne : f j x ≠ 0 := by
      intro h0
      exact hnot (LinearMap.mem_ker.mpr h0)
    have hall : ∀ y, f j' y = 0 := by
      intro y
      have hy : y - (f j y / f j x) • x ∈ LinearMap.ker (f j) := by
        rw [LinearMap.mem_ker, map_sub, LinearMap.map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, sub_self]
      have hyg : y - (f j y / f j x) • x ∈ LinearMap.ker (f j') := h_ker_le hy
      rw [LinearMap.mem_ker, map_sub, LinearMap.map_smul, smul_eq_mul] at hyg
      rw [LinearMap.mem_ker.mp hx, mul_zero, sub_zero] at hyg
      exact hyg
    rcases hf_surj j' 1 with ⟨y, hy⟩
    have : f j' y = 0 := hall y
    rw [this] at hy
    exact zero_ne_one hy
  exact hf_distinct j j' h_ker_eq

lemma difference_set_new_family_multiplier_congruence_image_eq
    {p r t M : ℕ} [Fact (Nat.Prime p)] [NeZero M]
    (R : Finset (ZMod ((t - 1) * (t + 1) * M)))
    (hinj : ∀ i₁ ∈ R, ∀ i₂ ∈ R, (i₁.val : ZMod M) = (i₂.val : ZMod M) → i₁ = i₂)
    (f : Fin t → (Fin r → ZMod p) →ₗ[ZMod p] ZMod p)
    (hf_distinct : ∀ j₁ j₂ : Fin t, LinearMap.ker (f j₁) = LinearMap.ker (f j₂) → j₁ = j₂)
    (hf_surj : ∀ j : Fin t, Function.Surjective (f j))
    (c : Fin t → ZMod p)
    (s : ℤ)
    (hs_ne : (s : ZMod p) ≠ 0)
    (g : (Fin r → ZMod p) × ZMod ((t + 1) * M))
    (h_step : ∀ x, (∃ d ∈ difference_set_new_family R f c, s • d = x) ↔ (∃ d ∈ difference_set_new_family R f c, d + g = x))
    (j : Fin t) :
    let S : Finset (ZMod ((t + 1) * M)) := R.image (fun i => (i.val : ZMod ((t + 1) * M)))
    let M_term := ((j.val + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M))
    S.image (fun x => s • (x + M_term)) = S.image (fun x => x + M_term + g.2) := by
  intro S M_term
  ext y
  simp only [Finset.mem_image, S, M_term]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    rcases hf_surj j ((i.val : ZMod p) + c j) with ⟨u, hu⟩
    let d : (Fin r → ZMod p) × ZMod ((t + 1) * M) :=
      (u, (i.val : ZMod ((t + 1) * M)) + ((j.val + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M)))
    have hd_mem : d ∈ difference_set_new_family R f c := by
      dsimp [difference_set_new_family]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hi, j, rfl, hu⟩
    have hsd_mem : ∃ d' ∈ difference_set_new_family R f c, d' + g = s • d := by
      rw [← h_step (s • d)]
      exact ⟨d, hd_mem, rfl⟩
    rcases hsd_mem with ⟨d', hd', hd'_eq⟩
    have hrel : s • d = d' + g := hd'_eq.symm
    dsimp [difference_set_new_family] at hd'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd'
    rcases hd' with ⟨i', hi', j', hd'_2, hd'_1⟩
    have hj' : j = j' := difference_set_new_family_multiplier_congruence_j_eq_of_step R hinj f hf_distinct hf_surj c s hs_ne g h_step d d' hrel i hi j rfl hu i' hi' j' hd'_2 hd'_1
    refine ⟨(i'.val : ZMod ((t + 1) * M)), ⟨i', hi', rfl⟩, ?_⟩
    have h2 : (s • d).2 = s • ((i.val : ZMod ((t + 1) * M)) + ((j.val + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M))) := rfl
    have h3 : (d' + g).2 = d'.2 + g.2 := rfl
    have this_eq : (s • d).2 = (d' + g).2 := congrArg Prod.snd hrel
    rw [← hj'] at hd'_2
    rw [h2, h3, hd'_2] at this_eq
    exact this_eq.symm
  · rintro ⟨_, ⟨i', hi', rfl⟩, rfl⟩
    rcases hf_surj j ((i'.val : ZMod p) + c j) with ⟨u', hu'⟩
    let d' : (Fin r → ZMod p) × ZMod ((t + 1) * M) :=
      (u', (i'.val : ZMod ((t + 1) * M)) + ((j.val + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M)))
    have hd'_mem : d' ∈ difference_set_new_family R f c := by
      dsimp [difference_set_new_family]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i', hi', j, rfl, hu'⟩
    have hd'g_mem : ∃ d ∈ difference_set_new_family R f c, s • d = d' + g := by
      rw [h_step (d' + g)]
      exact ⟨d', hd'_mem, rfl⟩
    rcases hd'g_mem with ⟨d, hd, hd_eq⟩
    have hrel : s • d = d' + g := hd_eq
    dsimp [difference_set_new_family] at hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rcases hd with ⟨i, hi, j'', hd_2, hd_1⟩
    have hj'' : j'' = j := difference_set_new_family_multiplier_congruence_j_eq_of_step R hinj f hf_distinct hf_surj c s hs_ne g h_step d d' hrel i hi j'' hd_2 hd_1 i' hi' j rfl hu'
    refine ⟨(i.val : ZMod ((t + 1) * M)), ⟨i, hi, rfl⟩, ?_⟩
    have h2 : (s • d).2 = s • d.2 := rfl
    have h3 : (d' + g).2 = ((i'.val : ZMod ((t + 1) * M)) + ((j.val + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M))) + g.2 := rfl
    have this_eq : (s • d).2 = (d' + g).2 := congrArg Prod.snd hrel
    rw [hj''] at hd_2
    rw [hd_2] at h2
    rw [h2, h3] at this_eq
    exact this_eq

open Classical in
/-- Multiplier congruence restriction: every multiplier s of the difference set constructed in Theorem 10 satisfies s ≡ 1 mod (t + 1). -/
theorem difference_set_new_family_multiplier_congruence
    {p r t M : ℕ} [Fact (Nat.Prime p)] [NeZero M]
    (hr : 2 ≤ r)
    (ht : 2 ≤ t)
    (R : Finset (ZMod ((t - 1) * (t + 1) * M)))
    (hR : R.Nonempty)
    (hinj : ∀ i₁ ∈ R, ∀ i₂ ∈ R,
      (i₁.val : ZMod M) = (i₂.val : ZMod M) → i₁ = i₂)
    (f : Fin t → (Fin r → ZMod p) →ₗ[ZMod p] ZMod p)
    (hf_distinct : ∀ j₁ j₂ : Fin t, LinearMap.ker (f j₁) = LinearMap.ker (f j₂) → j₁ = j₂)
    (hf_surj : ∀ j : Fin t, Function.Surjective (f j))
    (c : Fin t → ZMod p)
    (s : ℤ)
    (hmult : is_difference_set_multiplier (difference_set_new_family R f c) s) :
    (t : ℤ) + 1 ∣ s - 1 := by
  rcases hmult with ⟨hcop, g, h_img⟩
  have hs_ne : (s : ZMod p) ≠ 0 := difference_set_new_family_multiplier_congruence_s_ne_zero hr s hcop
  have h_step : ∀ x, (∃ d ∈ difference_set_new_family R f c, s • d = x) ↔ (∃ d ∈ difference_set_new_family R f c, d + g = x) := by
    intro x
    have := Finset.ext_iff.mp h_img x
    simp only [Finset.mem_image] at this
    exact this
  let S : Finset (ZMod ((t + 1) * M)) := R.image (fun i => (i.val : ZMod ((t + 1) * M)))
  have hS_nonempty : S.Nonempty := hR.image _
  have hS_inj : ∀ x ∈ S, ∀ y ∈ S,
      ZMod.castHom (dvd_mul_left M (t + 1)) (ZMod M) x =
      ZMod.castHom (dvd_mul_left M (t + 1)) (ZMod M) y → x = y := by
    intro x hx y hy hcast
    rw [Finset.mem_image] at hx hy
    rcases hx with ⟨i₁, hi₁, rfl⟩
    rcases hy with ⟨i₂, hi₂, rfl⟩
    have hdvd : M ∣ (t + 1) * M := dvd_mul_left M (t + 1)
    change (ZMod.cast (i₁.val : ZMod ((t + 1) * M)) : ZMod M) =
           (ZMod.cast (i₂.val : ZMod ((t + 1) * M)) : ZMod M) at hcast
    rw [ZMod.cast_natCast hdvd, ZMod.cast_natCast hdvd] at hcast
    have : i₁ = i₂ := hinj i₁ hi₁ i₂ hi₂ hcast
    rw [this]
  let j₀ : Fin t := ⟨0, by omega⟩
  let j₁ : Fin t := ⟨1, by omega⟩
  have h_img₀ := difference_set_new_family_multiplier_congruence_image_eq R hinj f hf_distinct hf_surj c s hs_ne g h_step j₀
  have h_img₁ := difference_set_new_family_multiplier_congruence_image_eq R hinj f hf_distinct hf_surj c s hs_ne g h_step j₁
  dsimp [S] at h_img₀ h_img₁
  let M_cast : ZMod ((t + 1) * M) := (M : ZMod ((t + 1) * M))
  have hj₀_term : ((j₀.val + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M)) = M_cast := by
    show ((0 + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M)) = (M : ZMod ((t + 1) * M))
    simp
  have hj₁_term : ((j₁.val + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M)) = (2 : ℕ) • M_cast := by
    show ((1 + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M)) = (2 : ℕ) • (M : ZMod ((t + 1) * M))
    push_cast
    rw [two_nsmul]
    ring
  rw [hj₀_term] at h_img₀
  rw [hj₁_term] at h_img₁
  have h1 : S.image (fun x => s • x + s • M_cast) = S.image (fun x => x + M_cast + g.2) := by
    have : (fun x : ZMod ((t + 1) * M) => s • x + s • M_cast) = (fun x => s • (x + M_cast)) := by
      funext x
      exact (smul_add s x M_cast).symm
    rw [this]
    exact h_img₀
  have h2 : S.image (fun x => s • x + (2 : ℕ) • (s • M_cast)) = S.image (fun x => x + (2 : ℕ) • M_cast + g.2) := by
    have : (fun x : ZMod ((t + 1) * M) => s • x + (2 : ℕ) • (s • M_cast)) = (fun x => s • (x + (2 : ℕ) • M_cast)) := by
      funext x
      rw [two_nsmul, two_nsmul, smul_add, smul_add]
    rw [this]
    exact h_img₁
  have h_cancel := difference_set_sumset_shift_cancel S M_cast g.2 s h1 h2
  have h_shift : ∀ x ∈ S, x + (s - 1) • (M : ZMod ((t + 1) * M)) ∈ S := by
    intro x hx
    rw [← h_cancel]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  have hM_pos : 0 < M := NeZero.pos M
  exact difference_set_shift_divides_of_injective_mod hM_pos s S hS_nonempty hS_inj h_shift
