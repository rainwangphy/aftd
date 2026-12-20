import AFTD.Prelude
import AFTD.Kb.NumberTheory.DyadicStepFromThreeBounds

/-!
# dyadic_fourth_difference_of_corner

Topic: elementary_number_theory   Node: a7d6bba625e7

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Multiplier for the normalized shift-four half-filter determinant.

In any commutative ring take three sequences a,b,c indexed by naturals. At each index assume a,b,c are multiples of 4,8,8 respectively. For forward differences with spacing two, suppose the first differences are multiples of 16, the second differences multiples of 32, and the fourth differences of a,b,c multiples of 256,128,512 respectively. Then the fourth difference of ac minus the square of b is a multiple of 2048 at every index.
-/

lemma dyadic_fourth_difference_of_corner_dvd_iter_three {R : Type} [CommRing R] (x : ℕ → R)
    (h2 : ∀ i, (32:R) ∣ (fwdDiff (2:ℕ))^[2] x i) (k : ℕ) :
    (32:R) ∣ (fwdDiff (2:ℕ))^[3] x k := by
  change (32:R) ∣ (fwdDiff (2:ℕ))^[2] x (k + 2) - (fwdDiff (2:ℕ))^[2] x k
  exact dvd_sub (h2 (k + 2)) (h2 k)

lemma dyadic_fourth_difference_of_corner_prod {R : Type} [CommRing R] (x y : ℕ → R)
    (hx : ∀ i, (4:R) ∣ x i) (hy : ∀ i, (8:R) ∣ y i)
    (hx1 : ∀ i, (16:R) ∣ fwdDiff (2:ℕ) x i) (hy1 : ∀ i, (16:R) ∣ fwdDiff (2:ℕ) y i)
    (hx2 : ∀ i, (32:R) ∣ (fwdDiff (2:ℕ))^[2] x i) (hy2 : ∀ i, (32:R) ∣ (fwdDiff (2:ℕ))^[2] y i)
    (hx4 : ∀ i, (256:R) ∣ (fwdDiff (2:ℕ))^[4] x i) (hy4 : ∀ i, (512:R) ∣ (fwdDiff (2:ℕ))^[4] y i)
    (j : ℕ) :
    (2048:R) ∣ (fwdDiff (2:ℕ))^[4] (fun i => x i * y i) j := by
  have hid : (fwdDiff (2:ℕ))^[4] (fun i => x i * y i) j =
      x (j + 8) * (fwdDiff (2:ℕ))^[4] y j +
      4 * (fwdDiff (2:ℕ)) x (j + 6) * (fwdDiff (2:ℕ))^[3] y j +
      6 * (fwdDiff (2:ℕ))^[2] x (j + 4) * (fwdDiff (2:ℕ))^[2] y j +
      4 * (fwdDiff (2:ℕ))^[3] x (j + 2) * (fwdDiff (2:ℕ)) y j +
      (fwdDiff (2:ℕ))^[4] x j * y j := by
    dsimp [fwdDiff]
    ring
  rw [hid]
  have t0 : (2048:R) ∣ x (j + 8) * (fwdDiff (2:ℕ))^[4] y j := by
    have : (2048:R) = 4 * 512 := by norm_num
    rw [this]
    exact mul_dvd_mul (hx (j + 8)) (hy4 j)
  have t1 : (2048:R) ∣ 4 * (fwdDiff (2:ℕ)) x (j + 6) * (fwdDiff (2:ℕ))^[3] y j := by
    have : 4 * (fwdDiff (2:ℕ)) x (j + 6) * (fwdDiff (2:ℕ))^[3] y j =
        4 * ((fwdDiff (2:ℕ)) x (j + 6) * (fwdDiff (2:ℕ))^[3] y j) := by ring
    rw [this]
    have h2048 : (2048:R) = 4 * (16 * 32) := by norm_num
    rw [h2048]
    exact mul_dvd_mul_left 4 (mul_dvd_mul (hx1 (j + 6))
      (dyadic_fourth_difference_of_corner_dvd_iter_three y hy2 j))
  have t2 : (2048:R) ∣ 6 * (fwdDiff (2:ℕ))^[2] x (j + 4) * (fwdDiff (2:ℕ))^[2] y j := by
    have : 6 * (fwdDiff (2:ℕ))^[2] x (j + 4) * (fwdDiff (2:ℕ))^[2] y j =
        3 * (2 * ((fwdDiff (2:ℕ))^[2] x (j + 4) * (fwdDiff (2:ℕ))^[2] y j)) := by ring
    rw [this]
    apply dvd_mul_of_dvd_right
    have h2048 : (2048:R) = 2 * (32 * 32) := by norm_num
    rw [h2048]
    exact mul_dvd_mul_left 2 (mul_dvd_mul (hx2 (j + 4)) (hy2 j))
  have t3 : (2048:R) ∣ 4 * (fwdDiff (2:ℕ))^[3] x (j + 2) * (fwdDiff (2:ℕ)) y j := by
    have : 4 * (fwdDiff (2:ℕ))^[3] x (j + 2) * (fwdDiff (2:ℕ)) y j =
        4 * ((fwdDiff (2:ℕ))^[3] x (j + 2) * (fwdDiff (2:ℕ)) y j) := by ring
    rw [this]
    have h2048 : (2048:R) = 4 * (32 * 16) := by norm_num
    rw [h2048]
    exact mul_dvd_mul_left 4 (mul_dvd_mul
      (dyadic_fourth_difference_of_corner_dvd_iter_three x hx2 (j + 2)) (hy1 j))
  have t4 : (2048:R) ∣ (fwdDiff (2:ℕ))^[4] x j * y j := by
    have : (2048:R) = 256 * 8 := by norm_num
    rw [this]
    exact mul_dvd_mul (hx4 j) (hy j)
  refine dvd_add (dvd_add (dvd_add (dvd_add t0 t1) t2) t3) t4

lemma dyadic_fourth_difference_of_corner_sq {R : Type} [CommRing R] (b : ℕ → R)
    (hb : ∀ i, (8:R) ∣ b i)
    (hb1 : ∀ i, (16:R) ∣ fwdDiff (2:ℕ) b i)
    (hb2 : ∀ i, (32:R) ∣ (fwdDiff (2:ℕ))^[2] b i)
    (hb4 : ∀ i, (128:R) ∣ (fwdDiff (2:ℕ))^[4] b i)
    (j : ℕ) :
    (2048:R) ∣ (fwdDiff (2:ℕ))^[4] (fun i => b i ^ 2) j := by
  have hid : (fwdDiff (2:ℕ))^[4] (fun i => b i ^ 2) j =
      (b (j + 8) + b j) * (fwdDiff (2:ℕ))^[4] b j +
      4 * (fwdDiff (2:ℕ)) b (j + 6) * (fwdDiff (2:ℕ))^[3] b j +
      6 * (fwdDiff (2:ℕ))^[2] b (j + 4) * (fwdDiff (2:ℕ))^[2] b j +
      4 * (fwdDiff (2:ℕ))^[3] b (j + 2) * (fwdDiff (2:ℕ)) b j := by
    dsimp [fwdDiff]
    ring
  rw [hid]
  have t04 : (2048:R) ∣ (b (j + 8) + b j) * (fwdDiff (2:ℕ))^[4] b j := by
    have hsum_id : b (j + 8) + b j =
        fwdDiff (2:ℕ) b (j + 6) + fwdDiff (2:ℕ) b (j + 4) +
        fwdDiff (2:ℕ) b (j + 2) + fwdDiff (2:ℕ) b j + 2 * b j := by
      dsimp [fwdDiff]
      ring
    rw [hsum_id]
    have h2b : (16:R) ∣ 2 * b j := by
      have h16 : (16:R) = 2 * 8 := by norm_num
      rw [h16]
      exact mul_dvd_mul_left 2 (hb j)
    have hsum : (16:R) ∣ fwdDiff (2:ℕ) b (j + 6) + fwdDiff (2:ℕ) b (j + 4) +
        fwdDiff (2:ℕ) b (j + 2) + fwdDiff (2:ℕ) b j + 2 * b j :=
      dvd_add (dvd_add (dvd_add (dvd_add (hb1 (j + 6)) (hb1 (j + 4))) (hb1 (j + 2))) (hb1 j)) h2b
    have h2048 : (2048:R) = 16 * 128 := by norm_num
    rw [h2048]
    exact mul_dvd_mul hsum (hb4 j)
  have t1 : (2048:R) ∣ 4 * (fwdDiff (2:ℕ)) b (j + 6) * (fwdDiff (2:ℕ))^[3] b j := by
    have : 4 * (fwdDiff (2:ℕ)) b (j + 6) * (fwdDiff (2:ℕ))^[3] b j =
        4 * ((fwdDiff (2:ℕ)) b (j + 6) * (fwdDiff (2:ℕ))^[3] b j) := by ring
    rw [this]
    have h2048 : (2048:R) = 4 * (16 * 32) := by norm_num
    rw [h2048]
    exact mul_dvd_mul_left 4 (mul_dvd_mul (hb1 (j + 6))
      (dyadic_fourth_difference_of_corner_dvd_iter_three b hb2 j))
  have t2 : (2048:R) ∣ 6 * (fwdDiff (2:ℕ))^[2] b (j + 4) * (fwdDiff (2:ℕ))^[2] b j := by
    have : 6 * (fwdDiff (2:ℕ))^[2] b (j + 4) * (fwdDiff (2:ℕ))^[2] b j =
        3 * (2 * ((fwdDiff (2:ℕ))^[2] b (j + 4) * (fwdDiff (2:ℕ))^[2] b j)) := by ring
    rw [this]
    apply dvd_mul_of_dvd_right
    have h2048 : (2048:R) = 2 * (32 * 32) := by norm_num
    rw [h2048]
    exact mul_dvd_mul_left 2 (mul_dvd_mul (hb2 (j + 4)) (hb2 j))
  have t3 : (2048:R) ∣ 4 * (fwdDiff (2:ℕ))^[3] b (j + 2) * (fwdDiff (2:ℕ)) b j := by
    have : 4 * (fwdDiff (2:ℕ))^[3] b (j + 2) * (fwdDiff (2:ℕ)) b j =
        4 * ((fwdDiff (2:ℕ))^[3] b (j + 2) * (fwdDiff (2:ℕ)) b j) := by ring
    rw [this]
    have h2048 : (2048:R) = 4 * (32 * 16) := by norm_num
    rw [h2048]
    exact mul_dvd_mul_left 4 (mul_dvd_mul
      (dyadic_fourth_difference_of_corner_dvd_iter_three b hb2 (j + 2)) (hb1 j))
  refine dvd_add (dvd_add (dvd_add t04 t1) t2) t3

theorem dyadic_fourth_difference_of_corner {R : Type} [CommRing R] (a b c : ℕ → R)
    (h : ∀ i, (4:R) ∣ a i ∧ (8:R) ∣ b i ∧ (8:R) ∣ c i)
    (h1 : ∀ i, (16:R) ∣ fwdDiff (2:ℕ) a i ∧ (16:R) ∣ fwdDiff (2:ℕ) b i ∧
      (16:R) ∣ fwdDiff (2:ℕ) c i)
    (h2 : ∀ i, (32:R) ∣ (fwdDiff (2:ℕ))^[2] a i ∧ (32:R) ∣ (fwdDiff (2:ℕ))^[2] b i ∧
      (32:R) ∣ (fwdDiff (2:ℕ))^[2] c i)
    (h4 : ∀ i, (256:R) ∣ (fwdDiff (2:ℕ))^[4] a i ∧ (128:R) ∣ (fwdDiff (2:ℕ))^[4] b i ∧
      (512:R) ∣ (fwdDiff (2:ℕ))^[4] c i) (j : ℕ) :
    (2048:R) ∣ (fwdDiff (2:ℕ))^[4] (fun i => a i * c i - b i ^ 2) j := by
  have hdiff : (fwdDiff (2:ℕ))^[4] (fun i => a i * c i - b i ^ 2) j =
      (fwdDiff (2:ℕ))^[4] (fun i => a i * c i) j - (fwdDiff (2:ℕ))^[4] (fun i => b i ^ 2) j := by
    dsimp [fwdDiff]
    ring
  rw [hdiff]
  have hac := dyadic_fourth_difference_of_corner_prod a c
    (fun i => (h i).1) (fun i => (h i).2.2)
    (fun i => (h1 i).1) (fun i => (h1 i).2.2)
    (fun i => (h2 i).1) (fun i => (h2 i).2.2)
    (fun i => (h4 i).1) (fun i => (h4 i).2.2) j
  have hb := dyadic_fourth_difference_of_corner_sq b
    (fun i => (h i).2.1)
    (fun i => (h1 i).2.1)
    (fun i => (h2 i).2.1)
    (fun i => (h4 i).2.1) j
  exact dvd_sub hac hb
