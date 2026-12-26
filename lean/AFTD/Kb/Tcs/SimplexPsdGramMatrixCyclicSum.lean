import AFTD.Prelude

/-!
# simplex_psd_gram_matrix_cyclic_sum

Topic: combinatorics   Node: 6cb19f3bd7e7

Provenance: helper lemma. arXiv:2612.41028 Theorem 3

Let q ≥ 2 be an integer, let E_F, β, k be real numbers, and let s ∈ Fin q. Then the cyclic shift sum ∑_{r=0}^{q-1} M_{r, r+s} of the q × q matrix M_{r,s} = E_F / q^2 + (β*k / q)*(δ_{r,s} - 1/q) equals (E_F - β*k)/q + β*k if s.val = 0, and (E_F - β*k)/q otherwise.
-/

lemma simplex_psd_gram_matrix_cyclic_sum_fin_add_eq_iff
    (q : ℕ) (hq : 2 ≤ q) (r s : Fin q) : r + s = r ↔ s.val = 0 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_add] at hv
    have hr : r.val < q := r.isLt
    have hs : s.val < q := s.isLt
    rcases (Nat.mod_eq_iff.mp hv) with ⟨hq0, _⟩ | ⟨_, k, hk⟩
    · omega
    · have hs_eq : s.val = q * k := by omega
      have hlt : q * k < q := by omega
      have hqpos : 0 < q := by omega
      have hklt : q * k < q * 1 := by simpa using hlt
      have hk1 : k < 1 := (Nat.mul_lt_mul_left hqpos).mp hklt
      have hk0 : k = 0 := by omega
      simpa [hk0] using hs_eq
  · intro hs
    apply Fin.ext
    rw [Fin.val_add, hs, Nat.add_zero, Nat.mod_eq_of_lt r.isLt]

/-- The cyclic shift sum of the q × q simplex Gram lift matrix equals (E_F - β*k)/q + 1_{s=0} β*k. -/
theorem simplex_psd_gram_matrix_cyclic_sum (q : ℕ) (hq : 2 ≤ q) (E_F β k : ℝ) (s : Fin q) :
    let M : Matrix (Fin q) (Fin q) ℝ := fun r s =>
      E_F / (q : ℝ)^2 + (β * k / (q : ℝ)) * ((if r = s then (1 : ℝ) else 0) - 1 / (q : ℝ))
    ∑ r : Fin q, M r (r + s) =
      (E_F - β * k) / (q : ℝ) + if s.val = 0 then β * k else 0 := by
  intro M
  have hqR : (q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    exact ne_of_gt this
  by_cases hs0 : s.val = 0
  · have hterm : ∀ r : Fin q, M r (r + s) =
        E_F / (q : ℝ)^2 + (β * k / (q : ℝ)) * ((1 : ℝ) - 1 / (q : ℝ)) := by
      intro r
      have hrs : r + s = r := (simplex_psd_gram_matrix_cyclic_sum_fin_add_eq_iff q hq r s).mpr hs0
      simp only [M]
      rw [hrs]
      simp
    calc
      ∑ r : Fin q, M r (r + s)
          = ∑ _r : Fin q, (E_F / (q : ℝ)^2 + (β * k / (q : ℝ)) * ((1 : ℝ) - 1 / (q : ℝ))) := by
              exact Finset.sum_congr rfl (fun r _ => hterm r)
      _ = (q : ℝ) * (E_F / (q : ℝ)^2 + (β * k / (q : ℝ)) * ((1 : ℝ) - 1 / (q : ℝ))) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      _ = (E_F - β * k) / (q : ℝ) + β * k := by
              field_simp
              ring
      _ = (E_F - β * k) / (q : ℝ) + if s.val = 0 then β * k else 0 := by simp [hs0]
  · have hterm : ∀ r : Fin q, M r (r + s) =
        E_F / (q : ℝ)^2 + (β * k / (q : ℝ)) * ((0 : ℝ) - 1 / (q : ℝ)) := by
      intro r
      have hne : r ≠ r + s := by
        intro hEq
        exact hs0 ((simplex_psd_gram_matrix_cyclic_sum_fin_add_eq_iff q hq r s).mp hEq.symm)
      simp only [M]
      simp [hne]
    calc
      ∑ r : Fin q, M r (r + s)
          = ∑ _r : Fin q, (E_F / (q : ℝ)^2 + (β * k / (q : ℝ)) * ((0 : ℝ) - 1 / (q : ℝ))) := by
              exact Finset.sum_congr rfl (fun r _ => hterm r)
      _ = (q : ℝ) * (E_F / (q : ℝ)^2 + (β * k / (q : ℝ)) * ((0 : ℝ) - 1 / (q : ℝ))) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      _ = (E_F - β * k) / (q : ℝ) := by
              field_simp
              ring
      _ = (E_F - β * k) / (q : ℝ) + if s.val = 0 then β * k else 0 := by simp [hs0]
