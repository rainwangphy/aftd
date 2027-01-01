import AFTD.Prelude

/-!
# odd_prime_round_multiples

Topic: graphs   Node: 99418df6c8c7

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

For natural b and positive natural L and D, and any nonnegative real b by b matrix z, there is a natural m ≥ L and a natural b by b matrix k such that the absolute value of D times (m zᵢⱼ − kᵢⱼ) is strictly less than one at every entry.
-/

theorem odd_prime_round_multiples (b L D : ℕ) (_hL : 0 < L) (hD : 0 < D)
    (z : Fin b → Fin b → ℝ) (hz : ∀ i j, 0 ≤ z i j) :
    ∃ m : ℕ, L ≤ m ∧ ∃ k : Fin b → Fin b → ℕ,
      ∀ i j, |(D:ℝ) * (m * z i j - k i j)| < 1 := by
  classical
  let u (n : ℕ) (i j : Fin b) := ((L*n : ℕ) : ℝ) * z i j
  have hu (n : ℕ) (i j : Fin b) : 0 ≤ u n i j :=
    mul_nonneg (by positivity) (hz i j)
  let v (n : ℕ) (i j : Fin b) := (D:ℝ) * (u n i j - ⌊u n i j⌋₊)
  have hv (n : ℕ) (i j : Fin b) : 0 ≤ v n i j :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Nat.floor_le (hu n i j)))
  have hb (n : ℕ) (i j : Fin b) : ⌊v n i j⌋₊ < D := by
    apply (Nat.floor_lt (hv n i j)).mpr
    exact mul_lt_of_lt_one_right (by positivity) (by linarith [Nat.lt_floor_add_one (u n i j)])
  let f (n : ℕ) (i j : Fin b) : Fin D := ⟨_,hb n i j⟩
  obtain ⟨a,c,hac,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := f) (fun _ => Set.mem_univ _)
  refine ⟨L*c-L*a,by rw [← Nat.mul_sub]; exact Nat.le_mul_of_pos_right _ (by omega),
    fun i j => ⌊u c i j⌋₊ - ⌊u a i j⌋₊,?_⟩
  intro i j
  have hc : L*a ≤ L*c := Nat.mul_le_mul_left _ hac.le
  have hf : ⌊u a i j⌋₊ ≤ ⌊u c i j⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hz i j))
  have he' : ⌊v a i j⌋₊ = ⌊v c i j⌋₊ :=
    congrArg Fin.val (congrFun (congrFun he i) j)
  change |(D:ℝ) * (((L*c-L*a:ℕ) : ℝ) * z i j -
    ((⌊u c i j⌋₊ - ⌊u a i j⌋₊:ℕ) : ℝ))| < 1
  rw [Nat.cast_sub hc,Nat.cast_sub hf,sub_mul]
  change |(D:ℝ) * ((u c i j - u a i j) - _)| < 1
  rw [show (D:ℝ) * ((u c i j - u a i j) - (↑⌊u c i j⌋₊ - ↑⌊u a i j⌋₊)) =
    v c i j - v a i j by unfold v; ring]
  have h1 := Nat.floor_le (hv a i j)
  have h2 := Nat.lt_floor_add_one (v a i j)
  rw [he'] at h1 h2
  exact abs_lt.mpr ⟨by linarith [Nat.floor_le (hv c i j)],
    by linarith [Nat.lt_floor_add_one (v c i j)]⟩
