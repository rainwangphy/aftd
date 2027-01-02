import AFTD.Prelude

/-!
# bivalued_bulk_price_bounds

Topic: fair_division   Node: bc4e23b8b702

Provenance: helper lemma. IN-3834, OP-4779. For bivalued_binary_efx_po_polytime. A fixed-level row bound for the greedy token order in bivalued_bulk_efx, experiments 102257 and 102262. The price and slot tests are from arXiv:2612.48002 Sections 2 and 3.

Fix nonnegative rational z, rational 1 ≤ R ≤ r, and natural high count q and depth D with D ≤ z and q ≤ D+1. Put c(s) equal to the nonnegative ceiling of (z+1-ceil(s))/s. Suppose that D+1 ≤ max(q+1,c(r)) and, if R < r, also c(R) < max(q+1,c(r)). Set p to R for zero depth and min(R,z/D) otherwise. Set e to the nonnegative ceiling of z-qR. Then 1 ≤ p ≤ r, e < p whenever p < r, z ≤ qp+e, and (q-1)p ≤ z using rational subtraction. If e is positive then p=R and qp+e-1 ≤ z.
-/

theorem bivalued_bulk_price_bounds (z r R : ℚ) (q D : ℕ)
    (hz : 0 ≤ z) (hR : 1 ≤ R) (hr : R ≤ r)
    (hd : (D : ℚ) ≤ z) (hq : q ≤ D+1)
    (hcap : R < r →
      ⌈(z+1-(⌈R⌉₊ : ℚ))/R⌉₊ < max (q+1) ⌈(z+1-(⌈r⌉₊ : ℚ))/r⌉₊)
    (hdepth : D+1 ≤ max (q+1) ⌈(z+1-(⌈r⌉₊ : ℚ))/r⌉₊) :
    let p := if D = 0 then R else min R (z/D)
    let e := ⌈z-q*R⌉₊
    1 ≤ p ∧ p ≤ r ∧ (p < r → (e : ℚ) < p) ∧
    z ≤ q*p + (e : ℚ) ∧ ((q : ℚ)-1)*p ≤ z ∧
    (0 < e → p = R ∧ q*p + (e : ℚ)-1 ≤ z) := by
  intro p e
  have Rp : 0 < R := by linarith
  have rp : 0 < r := by linarith
  have pos : 1 ≤ p := by
    dsimp [p]
    split
    · exact hR
    · rename_i h
      exact le_min hR ((one_le_div (by positivity : (0:ℚ) < D)).mpr hd)
  have sub : p ≤ R := by
    dsimp [p]
    split
    · exact le_rfl
    · exact min_le_left _ _
  have depth : D*p ≤ z := by
    by_cases b : D = 0
    · simp [b,hz]
    · rw [mul_comm]
      apply (le_div_iff₀ (by positivity : (0:ℚ) < D)).mp
      simp [p,b]
  have sat (hp : p < R) : z ≤ q*p := by
    have b : D ≠ 0 := by
      intro b
      simp [p,b] at hp
    have dp : (0:ℚ) < D := by positivity
    have small : z/D < R := by
      simpa [p,b] using hp
    have l : D ≤ q := by
      by_contra! gt
      have large : D < ⌈(z+1-(⌈r⌉₊ : ℚ))/r⌉₊ := by omega
      have h := (lt_div_iff₀ rp).mp (Nat.lt_ceil.mp large)
      have a := (div_lt_iff₀ dp).mp small
      nlinarith [Nat.le_ceil r]
    have eq : p = z/D := by simp [p,b,min_eq_right small.le]
    refine le_trans (b := (D:ℚ)*p) ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by linarith))
    rw [eq, mul_div_cancel₀ _ dp.ne']
  have low : z ≤ q*p + (e : ℚ) := by
    rcases sub.eq_or_lt with h|h
    · rw [h]
      linarith only [show z-q*R ≤ (e : ℚ) from Nat.le_ceil _]
    · exact (sat h).trans (le_add_of_nonneg_right (by positivity))
  have paid (he : 0 < e) : p = R := by
    have a : 0 < z - q*R := Nat.ceil_pos.mp he
    exact sub.eq_or_lt.resolve_right (fun h => by
      linarith only [a, sat h, mul_le_mul_of_nonneg_left sub (Nat.cast_nonneg q)])
  refine ⟨pos,sub.trans hr,?_,low,?_,?_⟩
  · intro hp
    by_cases he : 0 < e
    · have pr := paid he
      rw [pr] at hp ⊢
      have bound : ⌈(z+1-(⌈R⌉₊ : ℚ))/R⌉₊ ≤ q := by
        by_contra! gt
        have a : q < ⌈(z+1-(⌈r⌉₊ : ℚ))/r⌉₊ := by have := hcap hp; omega
        have c := (lt_div_iff₀ rp).mp (Nat.lt_ceil.mp a)
        have d : (⌈R⌉₊ : ℚ) ≤ ⌈r⌉₊ := by exact_mod_cast Nat.ceil_mono hr
        have mono : ⌈(z+1-(⌈r⌉₊ : ℚ))/r⌉₊ ≤ ⌈(z+1-(⌈R⌉₊ : ℚ))/R⌉₊ := by
          apply Nat.ceil_mono
          refine le_trans (div_le_div_of_nonneg_right (show z+1-(⌈r⌉₊:ℚ) ≤ z+1-(⌈R⌉₊:ℚ) by linarith only [d]) rp.le) ?_
          exact div_le_div_of_nonneg_left (by nlinarith) Rp hr
        have := hcap hp
        omega
      have a := (div_le_iff₀ Rp).mp (Nat.ceil_le.mp bound)
      have m : e < ⌈R⌉₊ := by
        have h : 1 ≤ ⌈R⌉₊ := Nat.ceil_pos.mpr Rp
        have h' : e ≤ ⌈R⌉₊ - 1 := Nat.ceil_le.mpr (by rw [Nat.cast_sub h]; push_cast; linarith)
        omega
      exact Nat.lt_ceil.mp m
    · rw [show e = 0 by omega, Nat.cast_zero]
      linarith
  · have a : (q:ℚ)-1 ≤ D := by
      have : (q:ℚ) ≤ D+1 := by exact_mod_cast hq
      linarith
    exact (mul_le_mul_of_nonneg_right a (by linarith)).trans depth
  · intro he
    refine ⟨paid he,?_⟩
    rw [paid he]
    have a : (e:ℚ) < z - q*R + 1 := Nat.ceil_lt_add_one (Nat.ceil_pos.mp he).le
    linarith
