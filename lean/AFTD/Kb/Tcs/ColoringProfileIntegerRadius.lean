import AFTD.Prelude

/-!
# coloring_profile_integer_radius

Topic: information   Node: d2e4d5caebc8

Provenance: helper lemma. Step toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For t,c ≥ 2 there exists a positive real radius ρ with cρ < 1 at which xρ ≤ (1 − (c−x)ρ)^t for every natural x < c and equality holds for some such x.
-/

theorem coloring_profile_integer_radius
    (t c : ℕ) (ht : 2 ≤ t) (hc : 2 ≤ c) :
    ∃ ρ : ℝ, 0 < ρ ∧ (c : ℝ) * ρ < 1 ∧
      (∀ x : ℕ, x < c → (x : ℝ) * ρ ≤ (1 - ((c : ℝ) - x) * ρ) ^ t) ∧
      (∃ x : ℕ, x < c ∧ (x : ℝ) * ρ = (1 - ((c : ℝ) - x) * ρ) ^ t) := by
  let f (x : ℕ) (z : ℝ) := (1 - ((c : ℝ)-x)*z)^t - x*z
  have hne : (Finset.range c).Nonempty := ⟨1,Finset.mem_range.mpr (by omega)⟩
  let g (z : ℝ) := (Finset.range c).inf' hne (fun x => f x z)
  have hcont : Continuous g := Continuous.finset_inf'_apply (f := f) hne
    (fun x _ => by unfold f; fun_prop)
  have hc' : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have hz0 : 0 < g 0 := by
    obtain ⟨x,_,hx⟩ := Finset.exists_mem_eq_inf' hne (fun x => f x 0)
    unfold g
    rw [hx]
    simp [f]
  let a := (c : ℝ)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := inv_lt_one_of_one_lt₀ hc'
  have hac : (c : ℝ)*a = 1 := mul_inv_cancel₀ (by positivity)
  have h1 : g a < 0 := by
    apply lt_of_le_of_lt (Finset.inf'_le (fun x => f x a)
      (show 1 ∈ Finset.range c from Finset.mem_range.mpr (by omega)))
    simp only [f, Nat.cast_one,sub_mul,hac,one_mul,sub_sub_cancel]
    exact sub_neg.mpr (by simpa using pow_lt_pow_right_of_lt_one₀ ha ha' (show 1 < t by omega))
  obtain ⟨ρ,hρ,he⟩ := intermediate_value_Icc' ha.le hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (g a) (g 0) from ⟨h1.le,hz0.le⟩)
  have hρ0 := hρ.1.lt_of_ne (by intro h; rw [← h] at he; exact hz0.ne he.symm)
  have hρa := hρ.2.lt_of_ne (by intro h; rw [← h,he] at h1; exact lt_irrefl _ h1)
  refine ⟨ρ,hρ0,(mul_lt_mul_of_pos_left hρa (show 0 < (c : ℝ) by positivity)).trans_eq hac,?_,?_⟩
  · intro x hx
    exact sub_nonneg.mp (he.ge.trans (Finset.inf'_le (fun x => f x ρ) (Finset.mem_range.mpr hx)))
  obtain ⟨x,hx,hh⟩ := Finset.exists_mem_eq_inf' hne (fun x => f x ρ)
  exact ⟨x, Finset.mem_range.mp hx, (sub_eq_zero.mp (hh.symm.trans he)).symm⟩
