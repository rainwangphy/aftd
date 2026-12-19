import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicSecondShiftEven
import AFTD.Kb.NumberTheory.SternDiatomicFourthShiftEven
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor

/-!
# stern_diatomic_fourth_shift_vanishing_iff

Topic: elementary_number_theory   Node: e48bf4b7e312

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Intermediate reduction for the dyadic shift criterion.

For every natural n the rational diatomic Hankel determinant at shift four is zero exactly if n=4k+1 for a natural k whose order 2k+1 determinant at shift two is zero.
-/

theorem stern_diatomic_fourth_shift_vanishing_iff (n : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 4 n).det = 0 ↔
      ∃ k : ℕ, n = 4*k+1 ∧ (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 2 (2*k+1)).det = 0 := by
  rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨m, rfl⟩
  · have hr2 : n = 2 * r := by omega
    constructor
    · intro hzero
      have hnz : (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 4 n).det ≠ 0 := by
        rw [hr2]
        unfold LUMoment.hankel
        exact stern_diatomic_fourth_shift_even r
      exact (hnz hzero).elim
    · rintro ⟨k, hk, -⟩
      omega
  · have hfactor :
        (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 4 (2*m+1)).det =
          (-1 : ℚ)^m *
            (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 2 (m+1)).det *
            (LUMoment.hankel (fun j => (sternDiatomic j : ℚ) + (sternDiatomic (j+1) : ℚ) +
              (sternDiatomic (j+2) : ℚ)) 2 m).det := by
      simpa using stern_diatomic_odd_order_factor 2 m
    have hp : ((-1 : ℚ)^m) ≠ 0 := pow_ne_zero m (by norm_num)
    have hT : (LUMoment.hankel (fun j => (sternDiatomic j : ℚ) + (sternDiatomic (j+1) : ℚ) +
              (sternDiatomic (j+2) : ℚ)) 2 m).det ≠ 0 :=
      stern_diatomic_filtered_second_shift m
    have hH4 :
        (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 4 (2*m+1)).det = 0 ↔
          (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 2 (m+1)).det = 0 := by
      rw [hfactor]
      constructor
      · intro h
        rcases mul_eq_zero.mp h with h1 | h2
        · rcases mul_eq_zero.mp h1 with h3 | h4
          · exact (hp h3).elim
          · exact h4
        · exact (hT h2).elim
      · intro h
        rw [h]
        simp
    rcases Nat.even_or_odd m with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hm : m = j + j := hj
      subst m
      constructor
      · intro hzero
        have h2 : (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 2 (j+j+1)).det = 0 :=
          hH4.mp hzero
        refine ⟨j, by omega, ?_⟩
        have harg : j + j + 1 = 2*j+1 := by omega
        rwa [harg] at h2
      · rintro ⟨k, hk, hkzero⟩
        have hk' : k = j := by omega
        subst k
        apply hH4.mpr
        have harg : j + j + 1 = 2*j+1 := by omega
        rwa [harg]
    · have hm : m = 2*j+1 := hj
      subst m
      constructor
      · intro hzero
        have h2 : (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 2 (2*j+1+1)).det = 0 :=
          hH4.mp hzero
        have harg : 2*j+1+1 = 2*(j+1) := by omega
        rw [harg] at h2
        exact (stern_diatomic_second_shift_even (j+1) h2).elim
      · rintro ⟨k, hk, -⟩
        omega
