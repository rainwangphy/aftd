import AFTD.Prelude
import AFTD.Kb.NumberTheory.PrimitiveProportionalIntegerMultiple
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# primitive_two_bounded_opposites

Topic: elementary_number_theory   Node: 8f860c0f14fb

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (supporting kernel and geometry)

A primitive positive two-term zero relation between bounded nonzero integers has total coefficient at most twice the bound.
-/

theorem primitive_two_bounded_opposites
    (m p q r s : ℤ) (hm : 0 ≤ m) (hp : 0 < p) (hq : 0 < q)
    (hr : |r| ≤ m) (hs : |s| ≤ m) (hrne : r ≠ 0)
    (hzero : p*r+q*s=0)
    (hprim : ∀ n : ℕ, (n:ℤ) ∣ p → (n:ℤ) ∣ q → n ∣ 1) :
    p+q ≤ 2*m := by
  have hrel : p*|r|=q*|s| := by
    have hz : p*r = -(q*s) := by linarith
    have h := congrArg abs hz
    simpa [abs_mul,abs_of_pos hp,abs_of_pos hq] using h
  let x : Fin 2 → ℤ := ![p,q]
  let y : Fin 2 → ℤ := ![|s|,|r|]
  have hx : ∀ i, 0 ≤ x i := by intro i; fin_cases i <;> simp [x] <;> omega
  have hxn : x ≠ 0 := by
    intro h
    have hh := congrFun h 0
    simp [x] at hh
    omega
  have hy : ∀ i, 0 ≤ y i := by intro i; fin_cases i <;> simp [y]
  have hprop : ∀ i j, x i*y j = x j*y i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [x,y] <;> nlinarith [hrel]
  have hpr : ∀ n : ℕ, (∀ i, (n:ℤ) ∣ x i) → n ∣ 1 := by
    intro n h
    apply hprim n
    · simpa [x] using h 0
    · simpa [x] using h 1
  obtain ⟨k,hk⟩ := primitive_proportional_integer_multiple x y hx hxn hy hprop hpr
  have hk0 : 0 < k := by
    by_contra! h
    have hz : k=0 := by omega
    have h1 := hk 1
    simp [x,y,hz] at h1
    exact hrne h1
  have h1 : |s|=(k:ℤ)*p := by simpa [x,y] using hk 0
  have h2 : |r|=(k:ℤ)*q := by simpa [x,y] using hk 1
  have hkz : (1:ℤ) ≤ k := by exact_mod_cast hk0
  have ha : 0 ≤ ((k:ℤ)-1)*p := mul_nonneg (by omega) (by omega)
  have hb : 0 ≤ ((k:ℤ)-1)*q := mul_nonneg (by omega) (by omega)
  nlinarith
