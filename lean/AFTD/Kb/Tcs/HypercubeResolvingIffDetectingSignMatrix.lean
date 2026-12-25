import AFTD.Prelude

/-!
# hypercube_resolving_iff_detecting_sign_matrix

Topic: combinatorics   Node: 97d623146279

Provenance: formalization of a published result. Source: arXiv:2612.39091 Lemma 2.1

Let n, q >= 1 be positive integers. An ordered set of landmarks S in ({0, 1}^n)^q resolves the binary hypercube Q_n if and only if the sign matrix W in {-1, 1}^{q x n} defined by W_{i, j} = 1 - 2 S_{i, j} is detecting (injective on {0, 1}^n). Furthermore, W is detecting if and only if every ternary vector z in {-1, 0, 1}^n with W z = 0 satisfies z = 0.
-/

open Finset

private lemma hypercube_resolving_iff_detecting_sign_matrix_bool_dist_eq (a b : ℤ)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (if a ≠ b then (1 : ℤ) else 0) = b + (1 - 2 * b) * a := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private lemma hypercube_resolving_iff_detecting_sign_matrix_cast_eq (n q : ℕ)
    (S : Matrix (Fin q) (Fin n) ℤ) (hS : ∀ i j, S i j = 0 ∨ S i j = 1)
    (x : Fin n → ℤ) (hx : ∀ j, x j = 0 ∨ x j = 1) (i : Fin q) :
    (hammingDist x (S i) : ℤ) = (∑ j, S i j) + Matrix.mulVec (fun i j => 1 - 2 * S i j) x i := by
  change ((Finset.filter (fun j => x j ≠ S i j) Finset.univ).card : ℤ) = _
  rw [card_eq_sum_ones]
  push_cast
  rw [sum_filter]
  have h_term : ∀ j, (if x j ≠ S i j then (1 : ℤ) else 0) = S i j + (1 - 2 * S i j) * x j := by
    intro j
    exact hypercube_resolving_iff_detecting_sign_matrix_bool_dist_eq (x j) (S i j) (hx j) (hS i j)
  simp_rw [h_term]
  rw [sum_add_distrib]
  rfl

private lemma hypercube_resolving_iff_detecting_sign_matrix_eq_iff (n q : ℕ)
    (S : Matrix (Fin q) (Fin n) ℤ) (hS : ∀ i j, S i j = 0 ∨ S i j = 1)
    (x y : Fin n → ℤ) (hx : ∀ j, x j = 0 ∨ x j = 1) (hy : ∀ j, y j = 0 ∨ y j = 1) :
    (∀ i : Fin q, hammingDist x (S i) = hammingDist y (S i)) ↔
      Matrix.mulVec (fun i j => 1 - 2 * S i j) x = Matrix.mulVec (fun i j => 1 - 2 * S i j) y := by
  constructor
  · intro h
    ext i
    have h1 := congr_arg (fun (k : ℕ) => (k : ℤ)) (h i)
    rw [hypercube_resolving_iff_detecting_sign_matrix_cast_eq n q S hS x hx i,
        hypercube_resolving_iff_detecting_sign_matrix_cast_eq n q S hS y hy i] at h1
    exact add_left_cancel h1
  · intro h i
    have h1 := congr_fun h i
    exact Nat.cast_injective (by rw [hypercube_resolving_iff_detecting_sign_matrix_cast_eq n q S hS x hx i,
                                     hypercube_resolving_iff_detecting_sign_matrix_cast_eq n q S hS y hy i, h1])

/-- Detecting sign matrices characterize hypercube resolving sets. -/
theorem hypercube_resolving_iff_detecting_sign_matrix (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q)
    (S : Matrix (Fin q) (Fin n) ℤ) (hS : ∀ i j, S i j = 0 ∨ S i j = 1) :
    ((∀ x y : Fin n → ℤ, (∀ j, x j = 0 ∨ x j = 1) → (∀ j, y j = 0 ∨ y j = 1) →
        (∀ i : Fin q, hammingDist x (S i) = hammingDist y (S i)) → x = y) ↔
      (∀ x y : Fin n → ℤ, (∀ j, x j = 0 ∨ x j = 1) → (∀ j, y j = 0 ∨ y j = 1) →
        Matrix.mulVec (fun i j => 1 - 2 * S i j) x = Matrix.mulVec (fun i j => 1 - 2 * S i j) y → x = y)) ∧
    ((∀ x y : Fin n → ℤ, (∀ j, x j = 0 ∨ x j = 1) → (∀ j, y j = 0 ∨ y j = 1) →
        Matrix.mulVec (fun i j => 1 - 2 * S i j) x = Matrix.mulVec (fun i j => 1 - 2 * S i j) y → x = y) ↔
      (∀ z : Fin n → ℤ, (∀ j, z j = -1 ∨ z j = 0 ∨ z j = 1) →
        Matrix.mulVec (fun i j => 1 - 2 * S i j) z = 0 → z = 0)) := by
  let W : Matrix (Fin q) (Fin n) ℤ := fun i j => 1 - 2 * S i j
  refine ⟨⟨fun h x y hx hy hxy => ?_, fun h x y hx hy hxy => ?_⟩,
          ⟨fun h z hz hz0 => ?_, fun h x y hx hy hxy => ?_⟩⟩
  · have h_eq : ∀ i, hammingDist x (S i) = hammingDist y (S i) :=
      (hypercube_resolving_iff_detecting_sign_matrix_eq_iff n q S hS x y hx hy).mpr hxy
    exact h x y hx hy h_eq
  · have h_eq : Matrix.mulVec W x = Matrix.mulVec W y :=
      (hypercube_resolving_iff_detecting_sign_matrix_eq_iff n q S hS x y hx hy).mp hxy
    exact h x y hx hy h_eq
  · let x : Fin n → ℤ := fun j => if z j = 1 then 1 else 0
    let y : Fin n → ℤ := fun j => if z j = -1 then 1 else 0
    have hx : ∀ j, x j = 0 ∨ x j = 1 := by
      intro j
      dsimp [x]
      split_ifs <;> simp
    have hy : ∀ j, y j = 0 ∨ y j = 1 := by
      intro j
      dsimp [y]
      split_ifs <;> simp
    have hsub : x - y = z := by
      ext j
      dsimp [x, y]
      rcases hz j with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    have hW : Matrix.mulVec W x = Matrix.mulVec W y := by
      rw [← sub_eq_zero, ← Matrix.mulVec_sub, hsub, hz0]
    have hxy : x = y := h x y hx hy hW
    rw [← hsub, hxy, sub_self]
  · have hz : ∀ j, (x - y) j = -1 ∨ (x - y) j = 0 ∨ (x - y) j = 1 := by
      intro j
      rcases hx j with hx0 | hx1 <;> rcases hy j with hy0 | hy1
      · simp [hx0, hy0]
      · simp [hx0, hy1]
      · simp [hx1, hy0]
      · simp [hx1, hy1]
    have hW0 : Matrix.mulVec W (x - y) = 0 := by
      rw [Matrix.mulVec_sub, hxy, sub_self]
    have hz0 : x - y = 0 := h (x - y) hz hW0
    exact sub_eq_zero.mp hz0
