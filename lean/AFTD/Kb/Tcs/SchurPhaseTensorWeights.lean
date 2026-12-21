import AFTD.Prelude
import AFTD.Kb.Tcs.SchurPhaseTensorSumFactor

/-!
# schur_phase_tensor_weights

Topic: quantum   Node: a66dd5838573

Provenance: helper lemma. Helper for OP-4043 on unique finite phase decompositions under tensor powers. Compare arXiv:2003.14405, Section 5.

For a collection P of matrices with a dual family of entrywise linear tests K taking value q on C, a nonnegative decomposition of the k-fold product of C supported on product words in P gives each word total weight q to the power k.
-/

set_option maxHeartbeats 1800000
open Finset

open scoped Classical in
theorem schur_phase_tensor_weights {N L M : Type} [Fintype N] [Fintype M] [DecidableEq L]
    (k : ℕ) (P : L → Matrix N N ℂ) (C : Matrix N N ℂ) (K : L → N → N → ℂ)
    (q : ℝ) (dual : ∀ a b, (∑ i, ∑ j, K a i j * P b i j) = if a=b then 1 else 0)
    (mean : ∀ a, (∑ i, ∑ j, K a i j * C i j) = (q:ℂ))
    (w : M → ℝ) (f : M → Matrix (Fin k → N) (Fin k → N) ℂ) (hw : ∀ m, 0 ≤ w m)
    (he : ∀ x y, (∑ m, (w m:ℂ) * f m x y) = ∏ i, C (x i) (y i))
    (hs : ∀ m, 0 < w m → ∃ a : Fin k → L, ∀ x y, f m x y = ∏ i, P (a i) (x i) (y i))
    (a : Fin k → L) :
    (∑ m, if (∀ x y, f m x y = ∏ i, P (a i) (x i) (y i)) then w m else 0) = q ^ k := by
  let X := Fin k → N
  let G (x y : X) := ∏ i, K (a i) (x i) (y i)
  let eval (Z : Matrix X X ℂ) := ∑ x, ∑ y, G x y * Z x y
  have val (b : Fin k → L) :
      (∑ x : X, ∑ y : X, G x y * (∏ i, P (b i) (x i) (y i))) =
      if a=b then 1 else 0 := by
    unfold G
    simp_rw [← prod_mul_distrib]
    rw [schur_phase_tensor_sum_factor (fun i s t => K (a i) s t * P (b i) s t)]
    simp_rw [dual]
    simp [prod_boole,funext_iff]
  have item (m) : (w m:ℂ) * eval (f m) =
      ((if (∀ x y, f m x y = ∏ i, P (a i) (x i) (y i)) then w m else 0 : ℝ):ℂ) := by
    rcases (hw m).eq_or_lt with hz|hp
    · simp [← hz]
    obtain ⟨b,hb⟩ := hs m hp
    have e : eval (f m) = if a=b then 1 else 0 := by
      unfold eval
      simp_rw [hb]
      exact val b
    split_ifs with h
    · have g : eval (f m) = 1 := by
        unfold eval
        simp_rw [h]
        simpa using val a
      rw [g,mul_one]
    · have hn : a ≠ b := by rintro rfl; exact h hb
      simp [e,hn]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_pow]
  simp_rw [← item]
  calc
    _ = ∑ x : X, ∑ y : X, G x y * ∏ i, C (x i) (y i) := by
      unfold eval
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← he x y,mul_sum]
      exact sum_congr rfl fun m _ => by ring
    _ = _ := by
      unfold G
      simp_rw [← prod_mul_distrib]
      rw [schur_phase_tensor_sum_factor (fun i s t => K (a i) s t * C s t)]
      simp [mean]
