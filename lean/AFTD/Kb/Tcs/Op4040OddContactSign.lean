import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op4040OddOrderLift

/-!
# op4040_odd_contact_sign

Topic: combinatorics   Node: f7894601d3a1

Provenance: helper lemma. OP-4040, IN-2720. Ordinary spherical design linear program as in arXiv:2612.00830, for the unrestricted radial question extending arXiv:2612.17520. See the spherical case of the conjecture before (16) in https://doi.org/10.22405/2226-8383-2024-25-4-53-73.

Let F be a zonal polynomial through m, nonnegative on the interval with nonpositive coefficients above p in dimension at least two. Suppose a nonnegative finite rule supported on its zeros has a negative moment at odd j≤m, zero moments at all other odd k≤p and nonpositive moments at every odd k above p through m where the coefficient is negative. Then the coefficient at j is nonnegative.
-/

open Finset ZonalShift

theorem op4040_odd_contact_sign (d p m : ℕ) (hd : 2 ≤ d) (j : ℕ)
    (jm : j ≤ m) (odd : j%2=1)
    (f : ℕ → ℝ)
    (ht : ∀ k, p < k → k ≤ m → f k ≤ 0)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    {ι : Type} (s : Finset ι) (b z : ι → ℝ)
    (hz : ∀ i ∈ s, 0 ≤ b i ∧ |z i| ≤ 1 ∧ spherical_zonal_series d m f (z i)=0)
    (hit : (∑ i ∈ s, b i*spherical_zonal_term d j (z i)) < 0)
    (holes : ∀ k, k ≤ p → k%2=1 → k ≠ j →
       (∑ i ∈ s, b i*spherical_zonal_term d k (z i)) = 0)
    (active : ∀ k, p < k → k ≤ m → k%2=1 → f k < 0 →
       (∑ i ∈ s, b i*spherical_zonal_term d k (z i)) ≤ 0) :
    0 ≤ f j := by
  let a (k : ℕ) := if k%2=1 then f k else 0
  have val (x : ℝ) : 2*spherical_zonal_series d m a x =
      spherical_zonal_series d m f x - spherical_zonal_series d m f (-x) := by
    simp only [spherical_zonal_series_eq_sum_term, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [parity _ _ hd]
    unfold a
    split_ifs <;> first | omega | ring
  let u k := ∑ i ∈ s, b i*spherical_zonal_term d k (z i)
  have ne : (∑ k ∈ range (m+1),a k*u k) ≤ 0 := by
    have e : (∑ k ∈ range (m+1),a k*u k) =
        ∑ i ∈ s,b i*spherical_zonal_series d m a (z i) := by
      simp only [u,spherical_zonal_series_eq_sum_term,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [e]
    refine sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hz i hi).1 ?_
    obtain ⟨_,hx,h⟩ := hz i hi
    linarith only [val (z i),h,hF (-z i) (by simpa using hx)]
  have mem : j ∈ range (m+1) := mem_range.mpr (by omega)
  rw [← add_sum_erase _ _ mem] at ne
  have aux : 0 ≤ ∑ k ∈ (range (m+1)).erase j,a k*u k := by
    refine sum_nonneg fun k hk => ?_
    have kj := (mem_erase.mp hk).1
    have km := mem_range.mp (mem_erase.mp hk).2
    unfold a
    split
    · rename_i ko
      rcases le_or_gt k p with lo|hi
      · change 0 ≤ f k * ∑ i ∈ s,b i*spherical_zonal_term d k (z i)
        rw [holes k lo ko kj,mul_zero]
      rcases (ht k hi (by omega)).eq_or_lt with eq|lt
      · rw [eq,zero_mul]
      exact mul_nonneg_of_nonpos_of_nonpos lt.le (active k hi (by omega) ko lt)
    · rw [zero_mul]
  have nn : a j*u j ≤ 0 := by linarith only [ne,aux]
  rw [show a j=f j from if_pos odd] at nn
  by_contra! bad
  exact (not_lt.mpr nn) (mul_pos_of_neg_of_neg bad hit)
