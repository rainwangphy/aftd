import AFTD.Prelude

/-!
# op_4147_partial_order_five

Topic: combinatorics   Node: c4e211ce84c4

Provenance: helper lemma. knowledgebase

For q = 5, N = 31, r = 2, and a = 2, for any primitive 31-st root of unity ζ in a field of characteristic 5, putting D = {j ∈ ℤ/31 : (ζ^j)^6 + ζ^j + 1 = 0}, there exist shifts s₀ = 0 and s₁ in ℤ/31 such that s₀ + D and s₁ + 2D are disjoint.
-/

private lemma op_4147_partial_order_five_no_square
    {K : Type*} [Field K] [CharP K 5] (x : K)
    (h1 : x ^ 6 + x + 1 = 0)
    (h2 : x ^ 12 + x ^ 2 + 1 = 0) : False := by
  have hx6 : x ^ 6 = -(x + 1) := by
    linear_combination h1
  have hx12 : x ^ 12 = (x + 1) ^ 2 := by
    calc
      x ^ 12 = (x ^ 6) ^ 2 := by ring
      _ = (-(x + 1)) ^ 2 := by rw [hx6]
      _ = (x + 1) ^ 2 := by ring
  have hquad2 : (2 : K) * (x ^ 2 + x + 1) = 0 := by
    have h2' : (x + 1) ^ 2 + x ^ 2 + 1 = 0 := by
      rw [← hx12]
      exact h2
    linear_combination h2'
  have h2ne : (2 : K) ≠ 0 := by
    have h : ((2 : ℕ) : K) ≠ 0 := by
      intro h0
      rw [CharP.cast_eq_zero_iff K 5 2] at h0
      norm_num at h0
    simpa using h
  have hquad : x ^ 2 + x + 1 = 0 :=
    (mul_eq_zero.mp hquad2).resolve_left h2ne
  have hx3 : x ^ 3 = 1 := by
    have hx31 : x ^ 3 - 1 = 0 := by
      calc x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1) := by ring
        _ = 0 := by rw [hquad, mul_zero]
    exact sub_eq_zero.mp hx31
  have hx6one : x ^ 6 = 1 := by
    calc x ^ 6 = (x ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hx3]; norm_num
  have hxneg2 : x = -2 := by
    have hx : 1 + x + 1 = 0 := by
      calc 1 + x + 1 = x ^ 6 + x + 1 := by rw [hx6one]
        _ = 0 := h1
    linear_combination hx
  rw [hxneg2] at hquad
  have h3 : (3 : K) = 0 := by
    norm_num at hquad ⊢
    exact hquad
  have h3ne : (3 : K) ≠ 0 := by
    have h : ((3 : ℕ) : K) ≠ 0 := by
      intro h0
      rw [CharP.cast_eq_zero_iff K 5 3] at h0
      norm_num at h0
    simpa using h
  exact h3ne h3

open Classical in
/-- OP-4147 special case q = 5: packing two disjoint Singer difference sets by doubling in characteristic 5. -/
theorem op_4147_partial_order_five
    {K : Type*} [Field K] [CharP K 5]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 31) :
    let D : Finset (ZMod 31) :=
      Finset.filter (fun j : ZMod 31 => (ζ ^ j.val) ^ 6 + ζ ^ j.val + 1 = 0) Finset.univ
    let a : ZMod 31 := (2 : ZMod 31)
    ∃ s : Fin 2 → ZMod 31,
      s 0 = 0 ∧
      Pairwise (fun i j => Disjoint (Finset.image (fun x => s i + a ^ (i : ℕ) * x) D)
                                   (Finset.image (fun x => s j + a ^ (j : ℕ) * x) D)) := by
  let D : Finset (ZMod 31) :=
    Finset.filter (fun j : ZMod 31 => (ζ ^ j.val) ^ 6 + ζ ^ j.val + 1 = 0) Finset.univ
  let a : ZMod 31 := (2 : ZMod 31)
  have hdisj : Disjoint D (Finset.image (fun x : ZMod 31 => (2 : ZMod 31) * x) D) := by
    rw [Finset.disjoint_iff_ne]
    intro u hu v hv huv
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    have huk : u = (2 : ZMod 31) * k := huv
    have h2val : (2 : ZMod 31).val = 2 := by decide
    have hval : u.val = 2 * k.val % 31 := by
      rw [huk, ZMod.val_mul, h2val]
    have horder : orderOf ζ = 31 := hζ.eq_orderOf.symm
    have hpow : ζ ^ u.val = (ζ ^ k.val) ^ 2 := by
      rw [hval]
      calc
        ζ ^ (2 * k.val % 31) = ζ ^ (2 * k.val % orderOf ζ) := by rw [horder]
        _ = ζ ^ (2 * k.val) := pow_mod_orderOf ζ _
        _ = ζ ^ (k.val * 2) := by rw [Nat.mul_comm]
        _ = (ζ ^ k.val) ^ 2 := by rw [pow_mul]
    have hkroot : (ζ ^ k.val) ^ 6 + ζ ^ k.val + 1 = 0 := by
      simpa [D] using hk
    have hu_root : (ζ ^ u.val) ^ 6 + ζ ^ u.val + 1 = 0 := by
      simpa [D] using hu
    have h2 : (ζ ^ k.val) ^ 12 + (ζ ^ k.val) ^ 2 + 1 = 0 := by
      have htmp := hu_root
      rw [hpow] at htmp
      have hpow12 : ((ζ ^ k.val) ^ 2) ^ 6 = (ζ ^ k.val) ^ 12 := by ring
      rwa [hpow12] at htmp
    exact op_4147_partial_order_five_no_square (ζ ^ k.val) hkroot h2
  refine ⟨fun _ => (0 : ZMod 31), rfl, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · exact hdisj
  · exact hdisj.symm
