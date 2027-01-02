import AFTD.Prelude
import AFTD.Kb.Tcs.Zmod2ToZmod3Sign
import AFTD.Kb.Tcs.Zmod2ToZmod3SignZero
import AFTD.Kb.Tcs.Zmod2ToZmod3SignMul

/-!
# affine_subspace_coord_determined_by_remaining

Topic: circuits   Node: a068a4de013e

Provenance: helper lemma. arXiv:2612.45030 Lemma 2 proof

Let $N > 1$ and let $T \subseteq (\mathbb{Z}/2\mathbb{Z})^N$ be a nonempty affine subspace with coordinates pairwise distinct up to negation whose modulo 3 sign sum never vanishes. If two points $x, y \in T$ agree on all coordinates except possibly $k$, then $x = y$.
-/

open Classical

lemma affineSubspaceCoord_zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  have : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  exact this a b

lemma affineSubspaceCoord_zmod2_add_eq_one_iff (a b : ZMod 2) : a + b = 1 ↔ a = 1 - b := by
  have : ∀ a b : ZMod 2, a + b = 1 ↔ a = 1 - b := by decide
  exact this a b

lemma affineSubspaceCoord_zmod2_to_zmod3_sign_add_one (a : ZMod 2) :
    zmod2_to_zmod3_sign (a + 1) = - zmod2_to_zmod3_sign a := by
  have : ∀ a : ZMod 2, zmod2_to_zmod3_sign (a + 1) = - zmod2_to_zmod3_sign a := by decide
  exact this a

lemma affineSubspaceCoord_vec_add_self (N : ℕ) (v : Fin N → ZMod 2) : v + v = 0 := by
  ext i
  have : ∀ a : ZMod 2, a + a = 0 := by decide
  exact this (v i)

lemma affineSubspaceCoord_vec_add_twice (N : ℕ) (z w : Fin N → ZMod 2) : z + w + w = z := by
  rw [add_assoc, affineSubspaceCoord_vec_add_self N w, add_zero]

def affineSubspaceCoordEquivAddDiff {N : ℕ}
    (T : AffineSubspace (ZMod 2) (Fin N → ZMod 2))
    {z₁ z₀ : Fin N → ZMod 2}
    (hz₁ : z₁ ∈ (T : Set (Fin N → ZMod 2)))
    (hz₀ : z₀ ∈ (T : Set (Fin N → ZMod 2))) :
    (T : Set (Fin N → ZMod 2)) ≃ (T : Set (Fin N → ZMod 2)) where
  toFun z := ⟨z.1 + (z₁ - z₀), by
    have h := T.smul_vsub_vadd_mem (1 : ZMod 2) hz₁ hz₀ z.2
    have heq : ((1 : ZMod 2) • (z₁ -ᵥ z₀) +ᵥ z.1 : Fin N → ZMod 2) = z.1 + (z₁ - z₀) := by
      ext i; simp [add_comm]
    exact heq ▸ h⟩
  invFun z := ⟨z.1 + (z₁ - z₀), by
    have h := T.smul_vsub_vadd_mem (1 : ZMod 2) hz₁ hz₀ z.2
    have heq : ((1 : ZMod 2) • (z₁ -ᵥ z₀) +ᵥ z.1 : Fin N → ZMod 2) = z.1 + (z₁ - z₀) := by
      ext i; simp [add_comm]
    exact heq ▸ h⟩
  left_inv z := Subtype.ext (affineSubspaceCoord_vec_add_twice N z.1 (z₁ - z₀))
  right_inv z := Subtype.ext (affineSubspaceCoord_vec_add_twice N z.1 (z₁ - z₀))

lemma affineSubspaceCoord_zmod3_eq_zero_of_eq_neg (S : ZMod 3) (h : S = -S) : S = 0 := by
  have : ∀ s : ZMod 3, s = -s → s = 0 := by decide
  exact this S h

theorem affineSubspaceCoord_sum_sign_pair_eq_zero {N : ℕ}
    (T : AffineSubspace (ZMod 2) (Fin N → ZMod 2))
    (i j : Fin N)
    (h_distinct : ¬ ((∀ x ∈ (T : Set (Fin N → ZMod 2)), x i = x j) ∨
                    (∀ x ∈ (T : Set (Fin N → ZMod 2)), x i = 1 - x j))) :
    ∑ z : (T : Set (Fin N → ZMod 2)), zmod2_to_zmod3_sign (z.1 i + z.1 j) = 0 := by
  have ⟨h1, h2⟩ : (¬ ∀ x ∈ (T : Set (Fin N → ZMod 2)), x i = x j) ∧
                  (¬ ∀ x ∈ (T : Set (Fin N → ZMod 2)), x i = 1 - x j) := by
    tauto
  obtain ⟨z₁, hz₁, hz₁_ne⟩ : ∃ x ∈ (T : Set (Fin N → ZMod 2)), x i ≠ x j := by
    simpa using h1
  obtain ⟨z₀, hz₀, hz₀_ne⟩ : ∃ x ∈ (T : Set (Fin N → ZMod 2)), x i ≠ 1 - x j := by
    simpa using h2
  have h_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hz₁_val : z₁ i + z₁ j = 1 := by
    have h_not : ¬ (z₁ i + z₁ j = 0) := fun h => hz₁_ne ((affineSubspaceCoord_zmod2_add_eq_zero_iff _ _).mp h)
    rcases h_cases (z₁ i + z₁ j) with h | h
    · contradiction
    · exact h
  have hz₀_val : z₀ i + z₀ j = 0 := by
    have h_not : ¬ (z₀ i + z₀ j = 1) := fun h => hz₀_ne ((affineSubspaceCoord_zmod2_add_eq_one_iff _ _).mp h)
    rcases h_cases (z₀ i + z₀ j) with h | h
    · exact h
    · contradiction
  let e := affineSubspaceCoordEquivAddDiff T hz₁ hz₀
  have hS : (∑ z : (T : Set (Fin N → ZMod 2)), zmod2_to_zmod3_sign (z.1 i + z.1 j)) =
            - (∑ z : (T : Set (Fin N → ZMod 2)), zmod2_to_zmod3_sign (z.1 i + z.1 j)) := by
    calc ∑ z : (T : Set (Fin N → ZMod 2)), zmod2_to_zmod3_sign (z.1 i + z.1 j)
      _ = ∑ z : (T : Set (Fin N → ZMod 2)), zmod2_to_zmod3_sign ((e z).1 i + (e z).1 j) :=
        (Equiv.sum_comp e _).symm
      _ = ∑ z : (T : Set (Fin N → ZMod 2)), - zmod2_to_zmod3_sign (z.1 i + z.1 j) := by
        refine Finset.sum_congr rfl ?_
        intro z _
        have hez : (e z).1 = z.1 + (z₁ - z₀) := rfl
        have : (z.1 + (z₁ - z₀)) i + (z.1 + (z₁ - z₀)) j =
            (z.1 i + z.1 j) + ((z₁ i + z₁ j) - (z₀ i + z₀ j)) := by
          simp only [Pi.add_apply, Pi.sub_apply]
          ring
        rw [hez, this, hz₁_val, hz₀_val, sub_zero]
        exact affineSubspaceCoord_zmod2_to_zmod3_sign_add_one (z.1 i + z.1 j)
      _ = - (∑ z : (T : Set (Fin N → ZMod 2)), zmod2_to_zmod3_sign (z.1 i + z.1 j)) := by
        rw [Finset.sum_neg_distrib]
  exact affineSubspaceCoord_zmod3_eq_zero_of_eq_neg _ hS

def affineSubspaceCoordEquivDirection {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    (s : AffineSubspace k V) {p : V} (hp : p ∈ s) :
    (s : Set V) ≃ (s.direction : Set V) where
  toFun x := ⟨x.1 -ᵥ p, (AffineSubspace.vsub_right_mem_direction_iff_mem hp x.1).2 x.2⟩
  invFun v := ⟨v.1 +ᵥ p, (AffineSubspace.vadd_mem_iff_mem_direction v.1 hp).2 v.2⟩
  left_inv x := Subtype.ext (vsub_vadd x.1 p)
  right_inv v := Subtype.ext (vadd_vsub v.1 p)

theorem affineSubspaceCoord_card_ne_zero {N : ℕ}
    (T : AffineSubspace (ZMod 2) (Fin N → ZMod 2))
    (hT : (T : Set (Fin N → ZMod 2)).Nonempty) :
    ((Fintype.card (T : Set (Fin N → ZMod 2)) : ZMod 3) ≠ 0) := by
  rcases hT with ⟨p, hp⟩
  have hcard : Fintype.card (T : Set (Fin N → ZMod 2)) =
    Fintype.card (T.direction : Set (Fin N → ZMod 2)) :=
    Fintype.card_congr (affineSubspaceCoordEquivDirection T hp)
  rw [hcard]
  have hcard_dir : Fintype.card (T.direction : Set (Fin N → ZMod 2)) =
    Fintype.card T.direction := rfl
  rw [hcard_dir]
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := T.direction)]
  have hcard2 : Fintype.card (ZMod 2) = 2 := rfl
  rw [hcard2]
  push_cast
  intro h
  have hunit : IsUnit (2 : ZMod 3) := by decide
  have : IsUnit ((2 : ZMod 3) ^ (Module.finrank (ZMod 2) T.direction)) := IsUnit.pow _ hunit
  rw [h] at this
  exact not_isUnit_zero this

lemma affineSubspaceCoord_sum_erase_split {N : ℕ} (k : Fin N) (f : Fin N → ZMod 3) :
    ∑ j, f j = f k + ∑ j ∈ Finset.univ.erase k, f j := by
  have : k ∈ Finset.univ := Finset.mem_univ k
  exact (Finset.add_sum_erase _ f this).symm

lemma affineSubspaceCoord_diff_eq_single {N : ℕ} (k : Fin N) (x y : Fin N → ZMod 2)
    (h_agree : ∀ i : Fin N, i ≠ k → x i = y i)
    (h_ne : x ≠ y) :
    (x - y) k = 1 ∧ ∀ i : Fin N, i ≠ k → (x - y) i = 0 := by
  have hxk : x k ≠ y k := by
    intro h
    apply h_ne
    ext i
    by_cases hi : i = k
    · rw [hi, h]
    · exact h_agree i hi
  have h1 : (x - y) k = 1 := by
    have : ∀ a b : ZMod 2, a ≠ b → a - b = 1 := by decide
    exact this (x k) (y k) hxk
  have h2 : ∀ i : Fin N, i ≠ k → (x - y) i = 0 := by
    intro i hi
    simp only [Pi.sub_apply]
    have : x i - y i = 0 := by rw [h_agree i hi, sub_self]
    exact this
  exact ⟨h1, h2⟩

lemma affineSubspaceCoord_zmod2_to_zmod3_sign_cases (a : ZMod 2) :
    zmod2_to_zmod3_sign a = 1 ∨ zmod2_to_zmod3_sign a = -1 := by
  have : ∀ a : ZMod 2, zmod2_to_zmod3_sign a = 1 ∨ zmod2_to_zmod3_sign a = -1 := by decide
  exact this a

lemma affineSubspaceCoord_zmod3_eq_zero_of_add_sub_ne_zero (R : ZMod 3) (s : ZMod 3)
    (hs : s = 1 ∨ s = -1) (h1 : R + s ≠ 0) (h2 : R - s ≠ 0) : R = 0 := by
  have : ∀ (R s : ZMod 3), (s = 1 ∨ s = -1) → R + s ≠ 0 → R - s ≠ 0 → R = 0 := by decide
  exact this R s hs h1 h2

lemma affineSubspaceCoord_R_zero_of_diff {N : ℕ}
    (T : AffineSubspace (ZMod 2) (Fin N → ZMod 2))
    (h_sum : ∀ x ∈ (T : Set (Fin N → ZMod 2)),
      ∑ j : Fin N, zmod2_to_zmod3_sign (x j) ≠ 0)
    (k : Fin N) (x y : Fin N → ZMod 2)
    (hx : x ∈ (T : Set (Fin N → ZMod 2))) (hy : y ∈ (T : Set (Fin N → ZMod 2)))
    (h_agree : ∀ i : Fin N, i ≠ k → x i = y i)
    (h_ne : x ≠ y)
    (z : (T : Set (Fin N → ZMod 2))) :
    ∑ i ∈ Finset.univ.erase k, zmod2_to_zmod3_sign (z.1 i) = 0 := by
  have hd := affineSubspaceCoord_diff_eq_single k x y h_agree h_ne
  let z' : Fin N → ZMod 2 := z.1 + (x - y)
  have hz' : z' ∈ (T : Set (Fin N → ZMod 2)) := by
    have h := T.smul_vsub_vadd_mem (1 : ZMod 2) hx hy z.2
    have heq : ((1 : ZMod 2) • (x -ᵥ y) +ᵥ z.1 : Fin N → ZMod 2) = z' := by
      ext i; simp [z', add_comm]
    exact heq ▸ h
  have hsum_z := h_sum z.1 z.2
  have hsum_z' := h_sum z' hz'
  rw [affineSubspaceCoord_sum_erase_split k (fun j => zmod2_to_zmod3_sign (z.1 j))] at hsum_z
  rw [affineSubspaceCoord_sum_erase_split k (fun j => zmod2_to_zmod3_sign (z' j))] at hsum_z'
  have hz'k : z' k = z.1 k + 1 := by
    change z.1 k + (x - y) k = z.1 k + 1
    rw [hd.1]
  have hz'other : ∀ i ∈ Finset.univ.erase k, z' i = z.1 i := by
    intro i hi
    have hi_ne : i ≠ k := (Finset.mem_erase.mp hi).1
    change z.1 i + (x - y) i = z.1 i
    rw [hd.2 i hi_ne, add_zero]
  have h_erase_eq : ∑ i ∈ Finset.univ.erase k, zmod2_to_zmod3_sign (z' i) =
      ∑ i ∈ Finset.univ.erase k, zmod2_to_zmod3_sign (z.1 i) := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [hz'other i hi]
  rw [h_erase_eq, hz'k, affineSubspaceCoord_zmod2_to_zmod3_sign_add_one] at hsum_z'
  set R := ∑ i ∈ Finset.univ.erase k, zmod2_to_zmod3_sign (z.1 i)
  have h1 : R + zmod2_to_zmod3_sign (z.1 k) ≠ 0 := by
    rw [add_comm]
    exact hsum_z
  have h2 : R - zmod2_to_zmod3_sign (z.1 k) ≠ 0 := by
    have : -zmod2_to_zmod3_sign (z.1 k) + R = R - zmod2_to_zmod3_sign (z.1 k) := by ring
    rw [← this]
    exact hsum_z'
  exact affineSubspaceCoord_zmod3_eq_zero_of_add_sub_ne_zero R (zmod2_to_zmod3_sign (z.1 k))
    (affineSubspaceCoord_zmod2_to_zmod3_sign_cases (z.1 k)) h1 h2

lemma affineSubspaceCoord_exists_ne_fin (N : ℕ) (hN : 1 < N) (k : Fin N) : ∃ j : Fin N, j ≠ k := by
  by_cases hk : k = ⟨0, by omega⟩
  · use ⟨1, hN⟩
    intro h
    have : (⟨1, hN⟩ : Fin N).val = (⟨0, by omega⟩ : Fin N).val := congrArg Fin.val (h.trans hk)
    exact Nat.succ_ne_zero 0 this
  · use ⟨0, by omega⟩
    intro h
    exact hk h.symm

lemma affineSubspaceCoord_sum_pair_eval_at_j {N : ℕ}
    (T : AffineSubspace (ZMod 2) (Fin N → ZMod 2))
    (k j : Fin N) (hjk : j ≠ k)
    (h_ortho : ∀ i j : Fin N, i ≠ j →
      ∑ z : (T : Set (Fin N → ZMod 2)), zmod2_to_zmod3_sign (z.1 i + z.1 j) = 0) :
    ∑ i ∈ Finset.univ.erase k, ∑ z : (T : Set (Fin N → ZMod 2)), zmod2_to_zmod3_sign (z.1 j + z.1 i) =
    (Fintype.card (T : Set (Fin N → ZMod 2)) : ZMod 3) := by
  have hj_mem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ hj_mem]
  have h_diag : ∑ z : (T : Set (Fin N → ZMod 2)), zmod2_to_zmod3_sign (z.1 j + z.1 j) =
      (Fintype.card (T : Set (Fin N → ZMod 2)) : ZMod 3) := by
    have h1 : ∀ z : (T : Set (Fin N → ZMod 2)), zmod2_to_zmod3_sign (z.1 j + z.1 j) = 1 := by
      intro z
      have : z.1 j + z.1 j = 0 := by
        have : ∀ a : ZMod 2, a + a = 0 := by decide
        exact this (z.1 j)
      rw [this, zmod2_to_zmod3_sign_zero]
    simp [h1]
  have h_off : ∑ i ∈ (Finset.univ.erase k).erase j,
      ∑ z : (T : Set (Fin N → ZMod 2)), zmod2_to_zmod3_sign (z.1 j + z.1 i) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    have : ∑ z : (T : Set (Fin N → ZMod 2)), zmod2_to_zmod3_sign (z.1 j + z.1 i) =
        ∑ z : (T : Set (Fin N → ZMod 2)), zmod2_to_zmod3_sign (z.1 i + z.1 j) := by
      congr 1; ext z; rw [add_comm]
    rw [this]
    exact h_ortho i j hij
  rw [h_diag, h_off, add_zero]

lemma affineSubspaceCoord_sum_comm_R_zero {N : ℕ}
    (T : AffineSubspace (ZMod 2) (Fin N → ZMod 2))
    (k j : Fin N)
    (hR : ∀ z : (T : Set (Fin N → ZMod 2)), ∑ i ∈ Finset.univ.erase k, zmod2_to_zmod3_sign (z.1 i) = 0) :
    ∑ i ∈ Finset.univ.erase k, ∑ z : (T : Set (Fin N → ZMod 2)), zmod2_to_zmod3_sign (z.1 j + z.1 i) = 0 := by
  rw [Finset.sum_comm]
  have : ∀ z : (T : Set (Fin N → ZMod 2)),
      ∑ i ∈ Finset.univ.erase k, zmod2_to_zmod3_sign (z.1 j + z.1 i) = 0 := by
    intro z
    have : ∑ i ∈ Finset.univ.erase k, zmod2_to_zmod3_sign (z.1 j + z.1 i) =
        zmod2_to_zmod3_sign (z.1 j) * ∑ i ∈ Finset.univ.erase k, zmod2_to_zmod3_sign (z.1 i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← zmod2_to_zmod3_sign_mul]
    rw [this, hR z, mul_zero]
  simp [this]

/-- Every coordinate on T is uniquely determined by the remaining coordinates when N > 1. -/
theorem affine_subspace_coord_determined_by_remaining
    (N : ℕ) (hN : 1 < N)
    (T : AffineSubspace (ZMod 2) (Fin N → ZMod 2))
    (hT_nonempty : (T : Set (Fin N → ZMod 2)).Nonempty)
    (h_distinct : ∀ i j : Fin N, i ≠ j →
      ¬ ((∀ x ∈ (T : Set (Fin N → ZMod 2)), x i = x j) ∨
         (∀ x ∈ (T : Set (Fin N → ZMod 2)), x i = 1 - x j)))
    (h_sum : ∀ x ∈ (T : Set (Fin N → ZMod 2)),
      ∑ j : Fin N, zmod2_to_zmod3_sign (x j) ≠ 0)
    (k : Fin N) (x y : Fin N → ZMod 2)
    (hx : x ∈ (T : Set (Fin N → ZMod 2))) (hy : y ∈ (T : Set (Fin N → ZMod 2)))
    (h_agree : ∀ i : Fin N, i ≠ k → x i = y i) :
    x = y := by
  by_contra h_ne
  have hR : ∀ z : (T : Set (Fin N → ZMod 2)),
      ∑ i ∈ Finset.univ.erase k, zmod2_to_zmod3_sign (z.1 i) = 0 :=
    affineSubspaceCoord_R_zero_of_diff T h_sum k x y hx hy h_agree h_ne
  obtain ⟨j, hjk⟩ := affineSubspaceCoord_exists_ne_fin N hN k
  have h_ortho : ∀ i j : Fin N, i ≠ j →
      ∑ z : (T : Set (Fin N → ZMod 2)), zmod2_to_zmod3_sign (z.1 i + z.1 j) = 0 := by
    intro i j hij
    exact affineSubspaceCoord_sum_sign_pair_eq_zero T i j (h_distinct i j hij)
  have h_eval := affineSubspaceCoord_sum_pair_eval_at_j T k j hjk h_ortho
  have h_zero := affineSubspaceCoord_sum_comm_R_zero T k j hR
  rw [h_zero] at h_eval
  have h_card_ne := affineSubspaceCoord_card_ne_zero T hT_nonempty
  exact h_card_ne h_eval.symm
