import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelRulerCover
import AFTD.Kb.Tcs.PinwheelRulerCoverValid

/-!
# pinwheel_ruler_exact_lifetime

Topic: combinatorics   Node: a2ed5d67fb94

Provenance: formalization of a published result. Source: arXiv:2612.45509 Corollary 4.1

For every natural number k with 1 ≤ k, the supremum in WithTop ℕ of all lengths N of windows admitting an assignment f : Fin N → Fin k with minimum separation 2^(f(t)) + 1 between identical tasks is 2^k - 1, and the ruler assignment t ↦ padicValNat 2 (t + 1) satisfies padicValNat 2 (t + 1) < k for all t ∈ Fin (2^k - 1) and separates any two slots with equal valuation by at least 2^(padicValNat 2 (t + 1)) + 1.
-/

lemma pinwheel_ruler_exact_lifetime_fin_lt_of_ne_last {k : ℕ} (x : Fin (k + 1)) (h : x.val ≠ k) : x.val < k := by
  have := x.isLt
  omega

lemma pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a + 1 + b < 2 ^ (k + 1) := by
  have : a + 1 + b < 2 ^ k + 2 ^ k := by omega
  rw [← mul_two, ← pow_succ] at this
  exact this

lemma pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt_zero {k a : ℕ} (ha : a < 2 ^ k) :
    a < 2 ^ (k + 1) := by
  have : a < 2 ^ k + 2 ^ k := by
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  rw [← mul_two, ← pow_succ] at this
  exact this

lemma pinwheel_ruler_exact_lifetime_not_covers_zero : ¬ ∃ f : Fin (2 ^ 0) → Fin 0, ∀ t u : Fin (2 ^ 0), t < u → f t = f u → 2 ^ (f t : ℕ) + 1 ≤ (u : ℕ) - (t : ℕ) := by
  intro ⟨f, _⟩
  exact IsEmpty.false (f 0)

lemma pinwheel_ruler_exact_lifetime_not_covers_step (k : ℕ)
    (ih : ¬ ∃ f : Fin (2 ^ k) → Fin k, ∀ t u : Fin (2 ^ k), t < u → f t = f u → 2 ^ (f t : ℕ) + 1 ≤ (u : ℕ) - (t : ℕ)) :
    ¬ ∃ f : Fin (2 ^ (k + 1)) → Fin (k + 1), ∀ t u : Fin (2 ^ (k + 1)), t < u → f t = f u → 2 ^ (f t : ℕ) + 1 ≤ (u : ℕ) - (t : ℕ) := by
  intro ⟨f, hf⟩
  by_cases hA : ∀ t : Fin (2 ^ (k + 1)), t.val < 2 ^ k → (f t).val ≠ k
  · have hg_def : ∀ s : Fin (2 ^ k), (f ⟨s.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt_zero s.isLt⟩).val < k := by
      intro s
      have hne := hA ⟨s.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt_zero s.isLt⟩ s.isLt
      exact pinwheel_ruler_exact_lifetime_fin_lt_of_ne_last _ hne
    let g : Fin (2 ^ k) → Fin k := fun s => ⟨(f ⟨s.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt_zero s.isLt⟩).val, hg_def s⟩
    apply ih
    refine ⟨g, ?_⟩
    intro s s' hss' heq
    have hs_lt : (⟨s.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt_zero s.isLt⟩ : Fin (2 ^ (k + 1))) < ⟨s'.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt_zero s'.isLt⟩ := hss'
    have hf_eq : f ⟨s.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt_zero s.isLt⟩ = f ⟨s'.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt_zero s'.isLt⟩ := by
      ext
      have : (g s).val = (g s').val := congr_arg Fin.val heq
      exact this
    have hsep := hf ⟨s.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt_zero s.isLt⟩ ⟨s'.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt_zero s'.isLt⟩ hs_lt hf_eq
    have hgt : (g s : ℕ) = (f ⟨s.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt_zero s.isLt⟩ : ℕ) := rfl
    rw [hgt]
    exact hsep
  · push Not at hA
    rcases hA with ⟨t1, ht1_lt, ht1_eq⟩
    have h_none : ∀ s : Fin (2 ^ k), (f ⟨t1.val + 1 + s.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt ht1_lt s.isLt⟩).val ≠ k := by
      intro s hs_k
      have hlt : t1 < ⟨t1.val + 1 + s.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt ht1_lt s.isLt⟩ := by
        show t1.val < t1.val + 1 + s.val
        omega
      have heq : f t1 = f ⟨t1.val + 1 + s.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt ht1_lt s.isLt⟩ := by
        ext
        rw [ht1_eq, hs_k]
      have hsep := hf t1 ⟨t1.val + 1 + s.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt ht1_lt s.isLt⟩ hlt heq
      have hsep' : 2 ^ (f t1 : ℕ) + 1 ≤ (t1.val + 1 + s.val) - (t1 : ℕ) := hsep
      rw [ht1_eq] at hsep'
      have hs_lt : s.val < 2 ^ k := s.isLt
      omega
    have hg_def : ∀ s : Fin (2 ^ k), (f ⟨t1.val + 1 + s.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt ht1_lt s.isLt⟩).val < k := by
      intro s
      exact pinwheel_ruler_exact_lifetime_fin_lt_of_ne_last _ (h_none s)
    let g : Fin (2 ^ k) → Fin k := fun s => ⟨(f ⟨t1.val + 1 + s.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt ht1_lt s.isLt⟩).val, hg_def s⟩
    apply ih
    refine ⟨g, ?_⟩
    intro s s' hss' heq
    let t_fin : Fin (2 ^ (k + 1)) := ⟨t1.val + 1 + s.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt ht1_lt s.isLt⟩
    let u_fin : Fin (2 ^ (k + 1)) := ⟨t1.val + 1 + s'.val, pinwheel_ruler_exact_lifetime_lt_two_pow_succ_of_lt ht1_lt s'.isLt⟩
    have hs_lt : t_fin < u_fin := by
      show t1.val + 1 + s.val < t1.val + 1 + s'.val
      omega
    have hf_eq : f t_fin = f u_fin := by
      ext
      have : (g s).val = (g s').val := congr_arg Fin.val heq
      exact this
    have hsep := hf t_fin u_fin hs_lt hf_eq
    have hgt : (g s : ℕ) = (f t_fin : ℕ) := rfl
    have hdiff : (u_fin : ℕ) - (t_fin : ℕ) = (s' : ℕ) - (s : ℕ) := by
      show (t1.val + 1 + s'.val) - (t1.val + 1 + s.val) = s'.val - s.val
      omega
    rw [hgt]
    rw [hdiff] at hsep
    exact hsep

lemma pinwheel_ruler_exact_lifetime_not_covers_two_pow (k : ℕ) :
    ¬ ∃ f : Fin (2 ^ k) → Fin k, ∀ t u : Fin (2 ^ k), t < u → f t = f u → 2 ^ (f t : ℕ) + 1 ≤ (u : ℕ) - (t : ℕ) := by
  induction' k with k ih
  · exact pinwheel_ruler_exact_lifetime_not_covers_zero
  · exact pinwheel_ruler_exact_lifetime_not_covers_step k ih

/-- Exact lifetime and valid ruler cover for the ruler instance F_k. -/
theorem pinwheel_ruler_exact_lifetime (k : ℕ) (hk : 1 ≤ k) : sSup { (n : ℕ∞) | ∃ N : ℕ, n = (N : ℕ∞) ∧ ∃ f : Fin N → Fin k, ∀ t u : Fin N, t < u → f t = f u → 2 ^ (f t : ℕ) + 1 ≤ (u : ℕ) - (t : ℕ) } = (2 ^ k - 1 : ℕ∞) ∧ (∀ (t : Fin (2 ^ k - 1)), padicValNat 2 (t.val + 1) < k) ∧ (∀ (t u : Fin (2 ^ k - 1)), t < u → padicValNat 2 (t.val + 1) = padicValNat 2 (u.val + 1) → 2 ^ (padicValNat 2 (t.val + 1)) + 1 ≤ (u : ℕ) - (t : ℕ)) := by
  have _ := hk
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · apply sSup_le
      rintro n ⟨N, rfl, f, hf⟩
      by_contra! hlt
      have hN : 2 ^ k ≤ N := by
        contrapose! hlt
        have : N ≤ 2 ^ k - 1 := by omega
        have h_eq : (2 ^ k - 1 : ℕ∞) = ((2 ^ k - 1 : ℕ) : ℕ∞) := by push_cast; rfl
        rw [h_eq]
        exact WithTop.coe_le_coe.mpr this
      apply pinwheel_ruler_exact_lifetime_not_covers_two_pow k
      refine ⟨f ∘ Fin.castLE hN, ?_⟩
      intro t u htu heq
      have htu' : Fin.castLE hN t < Fin.castLE hN u := htu
      have hsep := hf (Fin.castLE hN t) (Fin.castLE hN u) htu' heq
      exact hsep
    · apply le_sSup
      dsimp
      refine ⟨2 ^ k - 1, rfl, pinwheel_ruler_cover k, ?_⟩
      intro t u htu heq
      have heq_val : padicValNat 2 (t.val + 1) = padicValNat 2 (u.val + 1) := congr_arg Fin.val heq
      have hsep := pinwheel_ruler_cover_valid k t u htu heq_val
      have hft : (pinwheel_ruler_cover k t : ℕ) = padicValNat 2 (t.val + 1) := rfl
      rw [hft]
      exact hsep
  · intro t
    by_contra! h
    have hdvd : 2 ^ k ∣ t.val + 1 := dvd_trans (pow_dvd_pow 2 h) pow_padicValNat_dvd
    have hle : 2 ^ k ≤ t.val + 1 := Nat.le_of_dvd (by omega) hdvd
    have ht : t.val < 2 ^ k - 1 := t.isLt
    omega
  · exact pinwheel_ruler_cover_valid k
