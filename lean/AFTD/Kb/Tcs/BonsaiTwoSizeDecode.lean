import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# bonsai_two_size_decode

Topic: combinatorics   Node: 1b00aae4e932

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Auxiliary step for comparing hook moments by the sizes of omitted descendant subtrees.

For 1 ≤ k ≤ m and d ≤ k, the sum a/(m(m+1)) + c/(m+d) determines both nonnegative integers a and c under the proper-subtree packing bound k a < k+m, positivity of a if k=1, and a=c if k=m.
-/

theorem bonsai_two_size_decode {k m d a b c e : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (hd : d ≤ k) (ha : k*a < k+m) (hb : k*b < k+m)
    (h1 : k = 1 → 0 < a ∧ 0 < b)
    (hm : k = m → a = c ∧ b = e)
    (h : (a : ℚ) / ((m : ℚ)*(m+1)) + (c : ℚ) / ((m : ℚ)+d) =
         (b : ℚ) / ((m : ℚ)*(m+1)) + (e : ℚ) / ((m : ℚ)+d)) :
    a = b ∧ c = e := by
  have mp : 0 < m := by omega
  have mq : (0 : ℚ) < m := by exact_mod_cast mp
  have md : (0 : ℚ) < (m : ℚ) + d := by positivity
  have balance : a*(m+d)+c*(m*(m+1)) = b*(m+d)+e*(m*(m+1)) := by
    field_simp at h
    exact_mod_cast show (a:ℚ)*(m+d)+c*(m*(m+1)) = (b:ℚ)*(m+d)+e*(m*(m+1)) by
      linarith
  have bd : ∀ u v : ℕ, k*u < k+m → (k = 1 → 0 < v) → (k = m → v ≤ u → False) →
      u*(m+d) < v*(m+d) + m*(m+1) := by
    intro u v hu hv hdiag
    by_cases hle : u ≤ v
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hle) (Nat.lt_add_of_pos_right (by positivity))
    have hlt : k < m := by by_contra hh; exact hdiag (by omega) (by omega)
    by_cases he : k = 1
    · subst k
      have hvp := hv rfl
      have x : u ≤ m := by omega
      have hsmall := Nat.mul_le_mul x (show m+d ≤ m+1 by omega)
      exact lt_of_le_of_lt hsmall (Nat.lt_add_of_pos_left (by positivity))
    · have hu2 : 2*u ≤ m+1 := by
        have hge : 1 ≤ u := by omega
        have hprod := Nat.mul_le_mul_right (u-1) (show 2 ≤ k by omega)
        rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one] at hprod
        omega
      have aux := Nat.mul_le_mul hu2 (show m+d ≤ 2*m-1 by omega)
      have ha' := Nat.mul_lt_mul_of_pos_left (show 2*m-1 < 2*m by omega)
        (show 0 < m+1 by omega)
      nlinarith [Nat.zero_le (v*(m+d))]
  have ce : c = e := by
    rcases lt_trichotomy c e with hh|hh|hh
    · have hbd := bd a b ha (fun h' => (h1 h').2) (by intro h' hba; obtain ⟨_,_⟩ := hm h'; omega)
      have he := Nat.mul_le_mul_right (m*(m+1)) (show c+1 ≤ e by omega)
      nlinarith
    · exact hh
    · have hbd := bd b a hb (fun h' => (h1 h').1) (by intro h' hab; obtain ⟨_,_⟩ := hm h'; omega)
      have he := Nat.mul_le_mul_right (m*(m+1)) (show e+1 ≤ c by omega)
      nlinarith
  subst e
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega : 0 < m+d) (Nat.add_right_cancel balance),rfl⟩
