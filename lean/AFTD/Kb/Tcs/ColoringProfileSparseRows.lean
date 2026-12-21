import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileRowReserve
import AFTD.Kb.Tcs.ColoringProfileLongObstruction

/-!
# coloring_profile_sparse_rows

Topic: information   Node: 2ee67bb4f392

Provenance: helper lemma. Scalar certificates and sparse residual rows toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

Let A be nonempty, with each support having between 2 and t−1 rows in F of size t≥4. Let z,s be positive and 0≤h≤s^t. Set R_i=z times the number of incident letters and d_i=s+R_i. Suppose d_i≤1 and h+R_i≤d_i^t throughout F. If 2tR_i≤1 for every row or t(1−s)≤1, then h divided by the full product of d_i plus the sum over A of z divided by the product on its support is strictly below 1.
-/

open Finset in
theorem coloring_profile_sparse_rows {q t : ℕ} {ι : Type} [DecidableEq ι]
    (A : Finset (Fin q)) (B : Fin q → Finset ι) (F : Finset ι)
    (ht : 4 ≤ t) (hcard : F.card = t) (hne : A.Nonempty)
    (hf : ∀ x ∈ A, B x ⊆ F) (hb : ∀ x ∈ A, 2 ≤ (B x).card ∧ (B x).card < t)
    {s z h : ℝ} (hz : 0 < z) (hs : 0 < s) (hh : 0 ≤ h) (h0 : h ≤ s^t) :
    let R (i : ι) := ((A.filter (fun y => i ∈ B y)).card : ℝ)*z
    let d (i : ι) := s+R i
    (∀ i ∈ F, d i ≤ 1) →
    ((∀ i ∈ F, 2*(t : ℝ)*R i ≤ 1) ∨ t*(1-s) ≤ 1) →
    (∀ i ∈ F, h+R i ≤ d i ^t) →
    h/(∏ i ∈ F, d i) + (∑ x ∈ A, z/(∏ i ∈ B x, d i)) < 1 := by
  intro R d hle hsmall hfull
  have ht0 : 0 < t := by omega
  have ht' : (0 : ℝ) < t := by positivity
  have hR (i) : 0 ≤ R i := by unfold R; positivity
  have hd (i) : 0 < d i := add_pos_of_pos_of_nonneg hs (hR _)
  let g (i) := (1-h/(d i)^t)/R i
  have hg (i) (hi : i ∈ F) : R i*g i ≤ 1-h/(d i)^t := by
    unfold g
    rcases (hR i).eq_or_lt with he|he
    · rw [← he,zero_mul]
      exact sub_nonneg.mpr ((div_le_one (pow_pos (hd i) _)).mpr
        (by linarith only [hR i,hfull i hi]))
    exact (mul_div_cancel₀ _ he.ne').le
  have hcol (x) (hx : x ∈ A) :
      (t : ℝ)*(z/∏ i ∈ B x, d i) < ∑ i ∈ B x, z*g i := by
    have hbx := hb x hx
    have hbn : (B x).Nonempty := card_pos.mp (by omega)
    have hbp : (0 : ℝ) < (B x).card := by exact_mod_cast card_pos.mpr hbn
    have hslope (i) (hi : i ∈ B x) :
        (t : ℝ)*((d i)^(B x).card)⁻¹ < (B x).card*g i := by
      have hr : 0 < R i := mul_pos
        (by exact_mod_cast (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hi⟩⟩ :
          0 < (A.filter (fun y => i ∈ B y)).card)) hz
      have h1 := hfull i (hf x hx hi)
      have hp : 0 < 1-h/d i^t := sub_pos.mpr
        ((div_lt_one (pow_pos (hd i) _)).mpr (by linarith only [hr,h1]))
      have hrow := coloring_profile_row_reserve ht hbx.1 hbx.2 (q := d i) hr
        (by unfold d; linarith only [hs]) (hle i (hf x hx hi))
        (hsmall.imp (fun u => u i (hf x hx hi)) (by simp [d])) (by simpa [d] using h0) h1
      rw [div_lt_iff₀ hp] at hrow
      unfold g
      set W := 1-h/d i^t
      have := hd i
      field_simp
      linarith only [hrow]
    have h1 := ColoringLong.prod_le_avg_pow (B x) d hbn (fun i _ => hd i)
    rw [prod_inv_distrib] at h1
    have h2 := sum_lt_sum_of_nonempty hbn hslope
    rw [← mul_sum,← mul_sum] at h2
    rw [← mul_sum]
    apply lt_of_mul_lt_mul_left _ hbp.le
    rw [div_eq_mul_inv]
    linarith only [mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left h1 ht'.le).trans_lt h2) hz]
  have hcols := sum_lt_sum_of_nonempty hne hcol
  rw [← mul_sum] at hcols
  have hcount : (∑ x ∈ A, ∑ i ∈ B x, z*g i) = ∑ i ∈ F, R i*g i := by
    calc
      _ = ∑ x ∈ A, ∑ i ∈ F, if i ∈ B x then z*g i else 0 := by
        refine sum_congr rfl fun x hx => ?_
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hf x hx)]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
  rw [hcount] at hcols
  have hrows := hcols.trans_le (sum_le_sum hg)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hcard,mul_one] at hrows
  have hF : F.Nonempty := card_pos.mp (by omega)
  have hbase := ColoringLong.prod_le_avg_pow F d hF (fun i _ => hd i)
  rw [hcard,prod_inv_distrib] at hbase
  have hcore : (t : ℝ)*(h/∏ i ∈ F, d i) ≤ ∑ i ∈ F, h/d i^t := by
    simp only [div_eq_mul_inv,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hbase hh]
  apply lt_of_mul_lt_mul_left _ ht'.le
  linarith only [hrows,hcore]
