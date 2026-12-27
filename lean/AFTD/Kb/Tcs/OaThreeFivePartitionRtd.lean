import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrthogonalArray
import AFTD.Kb.Tcs.IsParallelClass
import AFTD.Kb.Tcs.IsResolvableTransversalDesign
import AFTD.Kb.Tcs.ZmodDiffIsUnitOfCoprimeSix

/-!
# oa_three_five_partition_rtd

Topic: combinatorics   Node: 5f75e32fbf71

Provenance: formalization of a published result. Source: scout/2612-40199-a-lower-bound-for-the-existence-of-oa-3-5-v.md:163-168

Let n ≥ 5 be an integer with gcd(n, 6) = 1. Then there exists an orthogonal array OA(3, 5, n) over ZMod n whose rows can be partitioned into n classes, each forming a resolvable transversal design RTD(2, 5, n).
-/

def oa_three_five_partition_rtd_eval_poly {n : ℕ} (a b c : ZMod n) (t : Fin 5) : ZMod n :=
  a * (t.val : ZMod n) * (t.val : ZMod n) + b * (t.val : ZMod n) + c

lemma oa_three_five_partition_rtd_eval_poly_linear_comb {n : ℕ}
    (y0 y1 y2 a0 b0 c0 a1 b1 c1 a2 b2 c2 : ZMod n) (t : Fin 5) :
    oa_three_five_partition_rtd_eval_poly
      (y0 * a0 + y1 * a1 + y2 * a2)
      (y0 * b0 + y1 * b1 + y2 * b2)
      (y0 * c0 + y1 * c1 + y2 * c2) t =
    y0 * oa_three_five_partition_rtd_eval_poly a0 b0 c0 t +
    y1 * oa_three_five_partition_rtd_eval_poly a1 b1 c1 t +
    y2 * oa_three_five_partition_rtd_eval_poly a2 b2 c2 t := by
  dsimp [oa_three_five_partition_rtd_eval_poly]; ring

lemma oa_three_five_partition_rtd_fin_to_zmod_bijective (n : ℕ) (hn : 5 ≤ n) :
    Function.Bijective (fun (a : Fin n) => (a.val : ZMod n)) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨?_, ?_⟩
  · intro x y h
    dsimp at h
    apply_fun ZMod.val at h
    rw [ZMod.val_natCast, ZMod.val_natCast] at h
    rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h
    exact Fin.ext h
  · intro x
    use ⟨x.val, ZMod.val_lt x⟩
    dsimp
    exact ZMod.natCast_zmod_val x

lemma oa_three_five_partition_rtd_poly_roots_zero (n : ℕ) (hn : 5 ≤ n) (hcop : n.Coprime 6)
    (t0 t1 t2 : Fin 5) (h01 : t0 ≠ t1) (h02 : t0 ≠ t2) (h12 : t1 ≠ t2)
    (a b c : ZMod n)
    (e0 : oa_three_five_partition_rtd_eval_poly a b c t0 = 0)
    (e1 : oa_three_five_partition_rtd_eval_poly a b c t1 = 0)
    (e2 : oa_three_five_partition_rtd_eval_poly a b c t2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have u01 : IsUnit ((t0.val : ZMod n) - (t1.val : ZMod n)) :=
    zmod_diff_isUnit_of_coprime_six n hn hcop t0 t1 h01
  have u02 : IsUnit ((t0.val : ZMod n) - (t2.val : ZMod n)) :=
    zmod_diff_isUnit_of_coprime_six n hn hcop t0 t2 h02
  have u12 : IsUnit ((t1.val : ZMod n) - (t2.val : ZMod n)) :=
    zmod_diff_isUnit_of_coprime_six n hn hcop t1 t2 h12
  set v0 := (t0.val : ZMod n)
  set v1 := (t1.val : ZMod n)
  set v2 := (t2.val : ZMod n)
  have d01 : a * (v0 + v1) + b = 0 := by
    have h : (v0 - v1) * (a * (v0 + v1) + b) = 0 := by
      calc (v0 - v1) * (a * (v0 + v1) + b)
        _ = oa_three_five_partition_rtd_eval_poly a b c t0 -
            oa_three_five_partition_rtd_eval_poly a b c t1 := by
          dsimp [oa_three_five_partition_rtd_eval_poly]; ring
        _ = 0 - 0 := by rw [e0, e1]
        _ = 0 := sub_zero 0
    exact (u01.mul_right_eq_zero).mp h
  have d02 : a * (v0 + v2) + b = 0 := by
    have h : (v0 - v2) * (a * (v0 + v2) + b) = 0 := by
      calc (v0 - v2) * (a * (v0 + v2) + b)
        _ = oa_three_five_partition_rtd_eval_poly a b c t0 -
            oa_three_five_partition_rtd_eval_poly a b c t2 := by
          dsimp [oa_three_five_partition_rtd_eval_poly]; ring
        _ = 0 - 0 := by rw [e0, e2]
        _ = 0 := sub_zero 0
    exact (u02.mul_right_eq_zero).mp h
  have ha : a = 0 := by
    have h : (v1 - v2) * a = 0 := by
      calc (v1 - v2) * a
        _ = (a * (v0 + v1) + b) - (a * (v0 + v2) + b) := by ring
        _ = 0 - 0 := by rw [d01, d02]
        _ = 0 := sub_zero 0
    have ha' : a * (v1 - v2) = 0 := by rw [mul_comm, h]
    exact (u12.mul_left_eq_zero).mp ha'
  have hb : b = 0 := by
    have h : a * (v0 + v1) + b = 0 := d01
    rw [ha, zero_mul, zero_add] at h
    exact h
  have hc : c = 0 := by
    have h : oa_three_five_partition_rtd_eval_poly a b c t0 = 0 := e0
    dsimp [oa_three_five_partition_rtd_eval_poly] at h
    rw [ha, hb] at h
    simp at h
    exact h
  exact ⟨ha, hb, hc⟩

lemma oa_three_five_partition_rtd_eval_poly_inj (n : ℕ) (hn : 5 ≤ n) (hcop : n.Coprime 6)
    (a1 b1 c1 a2 b2 c2 : ZMod n)
    (h : oa_three_five_partition_rtd_eval_poly a1 b1 c1 =
         oa_three_five_partition_rtd_eval_poly a2 b2 c2) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have h02 : (0 : Fin 5) ≠ 2 := by decide
  have h12 : (1 : Fin 5) ≠ 2 := by decide
  have e : ∀ t : Fin 5, oa_three_five_partition_rtd_eval_poly (a1 - a2) (b1 - b2) (c1 - c2) t = 0 := by
    intro t
    have ht : oa_three_five_partition_rtd_eval_poly a1 b1 c1 t =
              oa_three_five_partition_rtd_eval_poly a2 b2 c2 t := by rw [h]
    calc oa_three_five_partition_rtd_eval_poly (a1 - a2) (b1 - b2) (c1 - c2) t
      _ = oa_three_five_partition_rtd_eval_poly a1 b1 c1 t -
          oa_three_five_partition_rtd_eval_poly a2 b2 c2 t := by
        dsimp [oa_three_five_partition_rtd_eval_poly]; ring
      _ = 0 := sub_eq_zero.mpr ht
  obtain ⟨ha, hb, hc⟩ := oa_three_five_partition_rtd_poly_roots_zero n hn hcop 0 1 2 h01 h02 h12
    (a1 - a2) (b1 - b2) (c1 - c2) (e 0) (e 1) (e 2)
  exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb, sub_eq_zero.mp hc⟩

lemma oa_three_five_partition_rtd_linear_roots_zero (n : ℕ) (hn : 5 ≤ n) (hcop : n.Coprime 6)
    (t0 t1 : Fin 5) (h01 : t0 ≠ t1)
    (b c : ZMod n)
    (e0 : oa_three_five_partition_rtd_eval_poly 0 b c t0 = 0)
    (e1 : oa_three_five_partition_rtd_eval_poly 0 b c t1 = 0) :
    b = 0 ∧ c = 0 := by
  have u01 : IsUnit ((t0.val : ZMod n) - (t1.val : ZMod n)) :=
    zmod_diff_isUnit_of_coprime_six n hn hcop t0 t1 h01
  set v0 := (t0.val : ZMod n)
  set v1 := (t1.val : ZMod n)
  have hb : b = 0 := by
    have h : b * (v0 - v1) = 0 := by
      calc b * (v0 - v1)
        _ = oa_three_five_partition_rtd_eval_poly 0 b c t0 -
            oa_three_five_partition_rtd_eval_poly 0 b c t1 := by
          dsimp [oa_three_five_partition_rtd_eval_poly]; ring
        _ = 0 - 0 := by rw [e0, e1]
        _ = 0 := sub_zero 0
    exact (u01.mul_left_eq_zero).mp h
  have hc : c = 0 := by
    have h : oa_three_five_partition_rtd_eval_poly 0 b c t0 = 0 := e0
    dsimp [oa_three_five_partition_rtd_eval_poly] at h
    rw [hb] at h
    simp at h
    exact h
  exact ⟨hb, hc⟩

lemma oa_three_five_partition_rtd_poly_interp_three (n : ℕ) (hn : 5 ≤ n) (hcop : n.Coprime 6)
    (t0 t1 t2 : Fin 5) (h01 : t0 ≠ t1) (h02 : t0 ≠ t2) (h12 : t1 ≠ t2)
    (y0 y1 y2 : ZMod n) :
    ∃ a b c : ZMod n,
      oa_three_five_partition_rtd_eval_poly a b c t0 = y0 ∧
      oa_three_five_partition_rtd_eval_poly a b c t1 = y1 ∧
      oa_three_five_partition_rtd_eval_poly a b c t2 = y2 := by
  set v0 := (t0.val : ZMod n)
  set v1 := (t1.val : ZMod n)
  set v2 := (t2.val : ZMod n)
  have u01 : IsUnit (v0 - v1) := zmod_diff_isUnit_of_coprime_six n hn hcop t0 t1 h01
  have u02 : IsUnit (v0 - v2) := zmod_diff_isUnit_of_coprime_six n hn hcop t0 t2 h02
  have u12 : IsUnit (v1 - v2) := zmod_diff_isUnit_of_coprime_six n hn hcop t1 t2 h12
  have u10 : IsUnit (v1 - v0) := by rw [← neg_sub, IsUnit.neg_iff]; exact u01
  have u20 : IsUnit (v2 - v0) := by rw [← neg_sub, IsUnit.neg_iff]; exact u02
  have u21 : IsUnit (v2 - v1) := by rw [← neg_sub, IsUnit.neg_iff]; exact u12
  set d0 := (v0 - v1) * (v0 - v2)
  set d1 := (v1 - v0) * (v1 - v2)
  set d2 := (v2 - v0) * (v2 - v1)
  have hd0 : IsUnit d0 := u01.mul u02
  have hd1 : IsUnit d1 := u10.mul u12
  have hd2 : IsUnit d2 := u20.mul u21
  have inv0 : d0⁻¹ * d0 = 1 := ZMod.inv_mul_of_unit d0 hd0
  have inv1 : d1⁻¹ * d1 = 1 := ZMod.inv_mul_of_unit d1 hd1
  have inv2 : d2⁻¹ * d2 = 1 := ZMod.inv_mul_of_unit d2 hd2
  set a0 := d0⁻¹
  set b0 := - d0⁻¹ * (v1 + v2)
  set c0 := d0⁻¹ * (v1 * v2)
  set a1 := d1⁻¹
  set b1 := - d1⁻¹ * (v0 + v2)
  set c1 := d1⁻¹ * (v0 * v2)
  set a2 := d2⁻¹
  set b2 := - d2⁻¹ * (v0 + v1)
  set c2 := d2⁻¹ * (v0 * v1)
  have h00 : oa_three_five_partition_rtd_eval_poly a0 b0 c0 t0 = 1 := by
    dsimp [oa_three_five_partition_rtd_eval_poly, a0, b0, c0]
    have : d0⁻¹ * v0 * v0 + -d0⁻¹ * (v1 + v2) * v0 + d0⁻¹ * (v1 * v2) =
           d0⁻¹ * ((v0 - v1) * (v0 - v2)) := by ring
    rw [this, inv0]
  have h01_val : oa_three_five_partition_rtd_eval_poly a0 b0 c0 t1 = 0 := by
    dsimp [oa_three_five_partition_rtd_eval_poly, a0, b0, c0]
    have : d0⁻¹ * v1 * v1 + -d0⁻¹ * (v1 + v2) * v1 + d0⁻¹ * (v1 * v2) =
           d0⁻¹ * ((v1 - v1) * (v1 - v2)) := by ring
    rw [this, sub_self, zero_mul, mul_zero]
  have h02_val : oa_three_five_partition_rtd_eval_poly a0 b0 c0 t2 = 0 := by
    dsimp [oa_three_five_partition_rtd_eval_poly, a0, b0, c0]
    have : d0⁻¹ * v2 * v2 + -d0⁻¹ * (v1 + v2) * v2 + d0⁻¹ * (v1 * v2) =
           d0⁻¹ * ((v2 - v1) * (v2 - v2)) := by ring
    rw [this, sub_self, mul_zero, mul_zero]
  have h10 : oa_three_five_partition_rtd_eval_poly a1 b1 c1 t0 = 0 := by
    dsimp [oa_three_five_partition_rtd_eval_poly, a1, b1, c1]
    have : d1⁻¹ * v0 * v0 + -d1⁻¹ * (v0 + v2) * v0 + d1⁻¹ * (v0 * v2) =
           d1⁻¹ * ((v0 - v0) * (v0 - v2)) := by ring
    rw [this, sub_self, zero_mul, mul_zero]
  have h11 : oa_three_five_partition_rtd_eval_poly a1 b1 c1 t1 = 1 := by
    dsimp [oa_three_five_partition_rtd_eval_poly, a1, b1, c1]
    have : d1⁻¹ * v1 * v1 + -d1⁻¹ * (v0 + v2) * v1 + d1⁻¹ * (v0 * v2) =
           d1⁻¹ * ((v1 - v0) * (v1 - v2)) := by ring
    rw [this, inv1]
  have h12_val : oa_three_five_partition_rtd_eval_poly a1 b1 c1 t2 = 0 := by
    dsimp [oa_three_five_partition_rtd_eval_poly, a1, b1, c1]
    have : d1⁻¹ * v2 * v2 + -d1⁻¹ * (v0 + v2) * v2 + d1⁻¹ * (v0 * v2) =
           d1⁻¹ * ((v2 - v0) * (v2 - v2)) := by ring
    rw [this, sub_self, mul_zero, mul_zero]
  have h20 : oa_three_five_partition_rtd_eval_poly a2 b2 c2 t0 = 0 := by
    dsimp [oa_three_five_partition_rtd_eval_poly, a2, b2, c2]
    have : d2⁻¹ * v0 * v0 + -d2⁻¹ * (v0 + v1) * v0 + d2⁻¹ * (v0 * v1) =
           d2⁻¹ * ((v0 - v0) * (v0 - v1)) := by ring
    rw [this, sub_self, zero_mul, mul_zero]
  have h21 : oa_three_five_partition_rtd_eval_poly a2 b2 c2 t1 = 0 := by
    dsimp [oa_three_five_partition_rtd_eval_poly, a2, b2, c2]
    have : d2⁻¹ * v1 * v1 + -d2⁻¹ * (v0 + v1) * v1 + d2⁻¹ * (v0 * v1) =
           d2⁻¹ * ((v1 - v0) * (v1 - v1)) := by ring
    rw [this, sub_self, mul_zero, mul_zero]
  have h22 : oa_three_five_partition_rtd_eval_poly a2 b2 c2 t2 = 1 := by
    dsimp [oa_three_five_partition_rtd_eval_poly, a2, b2, c2]
    have : d2⁻¹ * v2 * v2 + -d2⁻¹ * (v0 + v1) * v2 + d2⁻¹ * (v0 * v1) =
           d2⁻¹ * ((v2 - v0) * (v2 - v1)) := by ring
    rw [this, inv2]
  use y0 * a0 + y1 * a1 + y2 * a2
  use y0 * b0 + y1 * b1 + y2 * b2
  use y0 * c0 + y1 * c1 + y2 * c2
  refine ⟨?_, ?_, ?_⟩
  · rw [oa_three_five_partition_rtd_eval_poly_linear_comb, h00, h10, h20]; ring
  · rw [oa_three_five_partition_rtd_eval_poly_linear_comb, h01_val, h11, h21]; ring
  · rw [oa_three_five_partition_rtd_eval_poly_linear_comb, h02_val, h12_val, h22]; ring

lemma oa_three_five_partition_rtd_poly_interp_two (n : ℕ) (hn : 5 ≤ n) (hcop : n.Coprime 6)
    (a : ZMod n) (t0 t1 : Fin 5) (h01 : t0 ≠ t1)
    (y0 y1 : ZMod n) :
    ∃ b c : ZMod n,
      oa_three_five_partition_rtd_eval_poly a b c t0 = y0 ∧
      oa_three_five_partition_rtd_eval_poly a b c t1 = y1 := by
  set v0 := (t0.val : ZMod n)
  set v1 := (t1.val : ZMod n)
  have u01 : IsUnit (v0 - v1) := zmod_diff_isUnit_of_coprime_six n hn hcop t0 t1 h01
  have inv01 : (v0 - v1)⁻¹ * (v0 - v1) = 1 := ZMod.inv_mul_of_unit _ u01
  set y0' := y0 - a * v0 * v0
  set y1' := y1 - a * v1 * v1
  set b := (y0' - y1') * (v0 - v1)⁻¹
  set c := y0' - b * v0
  use b, c
  refine ⟨?_, ?_⟩
  · dsimp [oa_three_five_partition_rtd_eval_poly, c]; ring
  · dsimp [oa_three_five_partition_rtd_eval_poly, c, b]
    have : a * v1 * v1 + (y0' - y1') * (v0 - v1)⁻¹ * v1 + (y0' - (y0' - y1') * (v0 - v1)⁻¹ * v0) =
           a * v1 * v1 + y0' - (y0' - y1') * ((v0 - v1)⁻¹ * (v0 - v1)) := by ring
    rw [this, inv01, mul_one]
    dsimp [y0', y1']; ring

/-- Partition of an OA(3, 5, n) into n resolvable transversal designs RTD(2, 5, n) for n ≥ 5 coprime to 6. -/
theorem oa_three_five_partition_rtd (n : ℕ) (hn : 5 ≤ n) (hcop : n.Coprime 6) :
    ∃ A : Set (Fin 5 → ZMod n),
      is_orthogonal_array 3 A ∧
      ∃ classes : Fin n → Set (Fin 5 → ZMod n),
        (∀ a, is_resolvable_transversal_design 5 n (classes a)) ∧
        (∀ r ∈ A, ∃! a, r ∈ classes a) ∧
        (∀ a, classes a ⊆ A) := by
  let A_set : Set (Fin 5 → ZMod n) :=
    { r | ∃ a b c : ZMod n, r = oa_three_five_partition_rtd_eval_poly a b c }
  let class_set (a : Fin n) : Set (Fin 5 → ZMod n) :=
    { r | ∃ b c : ZMod n, r = oa_three_five_partition_rtd_eval_poly (a.val : ZMod n) b c }
  let parallel_set (a : Fin n) (j : Fin n) : Set (Fin 5 → ZMod n) :=
    { r | ∃ c : ZMod n, r = oa_three_five_partition_rtd_eval_poly (a.val : ZMod n) (j.val : ZMod n) c }
  have hoa3 : is_orthogonal_array 3 A_set := by
    intro c hc y
    have h01 : c 0 ≠ c 1 := hc.ne (by decide)
    have h02 : c 0 ≠ c 2 := hc.ne (by decide)
    have h12 : c 1 ≠ c 2 := hc.ne (by decide)
    obtain ⟨a, b, c_val, ha0, ha1, ha2⟩ :=
      oa_three_five_partition_rtd_poly_interp_three n hn hcop (c 0) (c 1) (c 2) h01 h02 h12 (y 0) (y 1) (y 2)
    refine ⟨oa_three_five_partition_rtd_eval_poly a b c_val, ⟨⟨a, b, c_val, rfl⟩, ?_⟩, ?_⟩
    · intro ⟨i, hi⟩
      rcases i with _ | _ | _ | i
      · have : (⟨0, hi⟩ : Fin 3) = 0 := Fin.ext rfl
        rw [this]; exact ha0
      · have : (⟨1, hi⟩ : Fin 3) = 1 := Fin.ext rfl
        rw [this]; exact ha1
      · have : (⟨2, hi⟩ : Fin 3) = 2 := Fin.ext rfl
        rw [this]; exact ha2
      · omega
    · rintro r' ⟨⟨a', b', c', rfl⟩, hr'⟩
      have e0 : oa_three_five_partition_rtd_eval_poly (a' - a) (b' - b) (c' - c_val) (c 0) = 0 := by
        calc oa_three_five_partition_rtd_eval_poly (a' - a) (b' - b) (c' - c_val) (c 0)
          _ = oa_three_five_partition_rtd_eval_poly a' b' c' (c 0) -
              oa_three_five_partition_rtd_eval_poly a b c_val (c 0) := by
            dsimp [oa_three_five_partition_rtd_eval_poly]; ring
          _ = y 0 - y 0 := by rw [hr' 0, ha0]
          _ = 0 := sub_self _
      have e1 : oa_three_five_partition_rtd_eval_poly (a' - a) (b' - b) (c' - c_val) (c 1) = 0 := by
        calc oa_three_five_partition_rtd_eval_poly (a' - a) (b' - b) (c' - c_val) (c 1)
          _ = oa_three_five_partition_rtd_eval_poly a' b' c' (c 1) -
              oa_three_five_partition_rtd_eval_poly a b c_val (c 1) := by
            dsimp [oa_three_five_partition_rtd_eval_poly]; ring
          _ = y 1 - y 1 := by rw [hr' 1, ha1]
          _ = 0 := sub_self _
      have e2 : oa_three_five_partition_rtd_eval_poly (a' - a) (b' - b) (c' - c_val) (c 2) = 0 := by
        calc oa_three_five_partition_rtd_eval_poly (a' - a) (b' - b) (c' - c_val) (c 2)
          _ = oa_three_five_partition_rtd_eval_poly a' b' c' (c 2) -
              oa_three_five_partition_rtd_eval_poly a b c_val (c 2) := by
            dsimp [oa_three_five_partition_rtd_eval_poly]; ring
          _ = y 2 - y 2 := by rw [hr' 2, ha2]
          _ = 0 := sub_self _
      obtain ⟨da, db, dc⟩ := oa_three_five_partition_rtd_poly_roots_zero n hn hcop (c 0) (c 1) (c 2) h01 h02 h12
        (a' - a) (b' - b) (c' - c_val) e0 e1 e2
      rw [sub_eq_zero.mp da, sub_eq_zero.mp db, sub_eq_zero.mp dc]
  have hoa2 : ∀ a : Fin n, is_orthogonal_array 2 (class_set a) := by
    intro a c hc y
    have h01 : c 0 ≠ c 1 := hc.ne (by decide)
    obtain ⟨b, c_val, hb0, hb1⟩ :=
      oa_three_five_partition_rtd_poly_interp_two n hn hcop (a.val : ZMod n) (c 0) (c 1) h01 (y 0) (y 1)
    refine ⟨oa_three_five_partition_rtd_eval_poly (a.val : ZMod n) b c_val, ⟨⟨b, c_val, rfl⟩, ?_⟩, ?_⟩
    · intro ⟨i, hi⟩
      rcases i with _ | _ | i
      · have : (⟨0, hi⟩ : Fin 2) = 0 := Fin.ext rfl
        rw [this]; exact hb0
      · have : (⟨1, hi⟩ : Fin 2) = 1 := Fin.ext rfl
        rw [this]; exact hb1
      · omega
    · rintro r' ⟨⟨b', c', rfl⟩, hr'⟩
      have e0 : oa_three_five_partition_rtd_eval_poly 0 (b' - b) (c' - c_val) (c 0) = 0 := by
        calc oa_three_five_partition_rtd_eval_poly 0 (b' - b) (c' - c_val) (c 0)
          _ = oa_three_five_partition_rtd_eval_poly (a.val : ZMod n) b' c' (c 0) -
              oa_three_five_partition_rtd_eval_poly (a.val : ZMod n) b c_val (c 0) := by
            dsimp [oa_three_five_partition_rtd_eval_poly]; ring
          _ = y 0 - y 0 := by rw [hr' 0, hb0]
          _ = 0 := sub_self _
      have e1 : oa_three_five_partition_rtd_eval_poly 0 (b' - b) (c' - c_val) (c 1) = 0 := by
        calc oa_three_five_partition_rtd_eval_poly 0 (b' - b) (c' - c_val) (c 1)
          _ = oa_three_five_partition_rtd_eval_poly (a.val : ZMod n) b' c' (c 1) -
              oa_three_five_partition_rtd_eval_poly (a.val : ZMod n) b c_val (c 1) := by
            dsimp [oa_three_five_partition_rtd_eval_poly]; ring
          _ = y 1 - y 1 := by rw [hr' 1, hb1]
          _ = 0 := sub_self _
      obtain ⟨db, dc⟩ := oa_three_five_partition_rtd_linear_roots_zero n hn hcop (c 0) (c 1) h01
        (b' - b) (c' - c_val) e0 e1
      rw [sub_eq_zero.mp db, sub_eq_zero.mp dc]
  have hpc : ∀ (a : Fin n) (j : Fin n), is_parallel_class (parallel_set a j) := by
    intro a j i x
    set vi : ZMod n := (i.val : ZMod n)
    set va : ZMod n := (a.val : ZMod n)
    set vj : ZMod n := (j.val : ZMod n)
    set c : ZMod n := x - va * vi * vi - vj * vi
    refine ⟨oa_three_five_partition_rtd_eval_poly va vj c, ⟨⟨c, rfl⟩, ?_⟩, ?_⟩
    · dsimp [oa_three_five_partition_rtd_eval_poly, c]; ring
    · rintro r' ⟨⟨c', rfl⟩, hr'⟩
      have h_poly : oa_three_five_partition_rtd_eval_poly va vj c' i - va * vi * vi - vj * vi = c' := by
        dsimp [oa_three_five_partition_rtd_eval_poly, vi]; ring
      have hr'' : oa_three_five_partition_rtd_eval_poly va vj c' i = x := hr'
      rw [hr''] at h_poly
      have hc : c' = c := h_poly.symm
      rw [hc]
  have hp_cover : ∀ (a : Fin n) (r : Fin 5 → ZMod n),
      r ∈ class_set a → ∃! j : Fin n, r ∈ parallel_set a j := by
    intro a r hr
    rcases hr with ⟨b, c, rfl⟩
    obtain ⟨j, hj⟩ := (oa_three_five_partition_rtd_fin_to_zmod_bijective n hn).2 b
    dsimp at hj
    refine ⟨j, ?_, ?_⟩
    · refine ⟨c, ?_⟩
      rw [hj]
    · intro j' hj'
      rcases hj' with ⟨c', hc'⟩
      have heq : oa_three_five_partition_rtd_eval_poly (a.val : ZMod n) (j'.val : ZMod n) c' =
                 oa_three_five_partition_rtd_eval_poly (a.val : ZMod n) (j.val : ZMod n) c := by
        rw [← hc', hj]
      obtain ⟨-, hj_eq, -⟩ := oa_three_five_partition_rtd_eval_poly_inj n hn hcop
        (a.val : ZMod n) (j'.val : ZMod n) c'
        (a.val : ZMod n) (j.val : ZMod n) c heq
      exact (oa_three_five_partition_rtd_fin_to_zmod_bijective n hn).1 hj_eq
  have hp_sub : ∀ (a : Fin n) (j : Fin n), parallel_set a j ⊆ class_set a := by
    intro a j r hr
    rcases hr with ⟨c, rfl⟩
    exact ⟨(j.val : ZMod n), c, rfl⟩
  have hrtd : ∀ a : Fin n, is_resolvable_transversal_design 5 n (class_set a) := by
    intro a
    exact ⟨hoa2 a, parallel_set a, hpc a, hp_cover a, hp_sub a⟩
  have hclass_cover : ∀ r ∈ A_set, ∃! a : Fin n, r ∈ class_set a := by
    intro r hr
    rcases hr with ⟨a, b, c, rfl⟩
    obtain ⟨k, hk⟩ := (oa_three_five_partition_rtd_fin_to_zmod_bijective n hn).2 a
    dsimp at hk
    refine ⟨k, ?_, ?_⟩
    · refine ⟨b, c, ?_⟩
      rw [hk]
    · intro k' hk'
      rcases hk' with ⟨b', c', hc'⟩
      have heq : oa_three_five_partition_rtd_eval_poly (k'.val : ZMod n) b' c' =
                 oa_three_five_partition_rtd_eval_poly (k.val : ZMod n) b c := by
        rw [← hc', hk]
      obtain ⟨hk_eq, -, -⟩ := oa_three_five_partition_rtd_eval_poly_inj n hn hcop
        (k'.val : ZMod n) b' c'
        (k.val : ZMod n) b c heq
      exact (oa_three_five_partition_rtd_fin_to_zmod_bijective n hn).1 hk_eq
  have hclass_sub : ∀ a : Fin n, class_set a ⊆ A_set := by
    intro a r hr
    rcases hr with ⟨b, c, rfl⟩
    exact ⟨(a.val : ZMod n), b, c, rfl⟩
  refine ⟨A_set, hoa3, class_set, hrtd, hclass_cover, hclass_sub⟩
