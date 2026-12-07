import AFTD.Prelude
import AFTD.Kb.NumberTheory.PrimitiveProportionalIntegerMultiple
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# primitive_positive_triangle_cofactors

Topic: elementary_number_theory   Node: 6c98d0db1a09

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (kernel coefficient interface)

For a nondegenerate positive primitive three-column kernel, the absolute cofactors are a common positive integer multiple of the three kernel coefficients.
-/

theorem primitive_positive_triangle_cofactors
    (a b c : ℤ × ℤ) (r s t : ℤ)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hx : r*a.1+s*b.1+t*c.1 = 0)
    (hy : r*a.2+s*b.2+t*c.2 = 0)
    (hind : a.1*b.2-a.2*b.1 ≠ 0)
    (hprim : ∀ n : ℕ, (n:ℤ) ∣ r → (n:ℤ) ∣ s → (n:ℤ) ∣ t → n ∣ 1) :
    ∃ k : ℕ, 0 < k ∧
      |b.1*c.2-b.2*c.1| = (k:ℤ)*r ∧
      |c.1*a.2-c.2*a.1| = (k:ℤ)*s ∧
      |a.1*b.2-a.2*b.1| = (k:ℤ)*t := by
  let A : ℤ := b.1*c.2-b.2*c.1
  let B : ℤ := c.1*a.2-c.2*a.1
  let C : ℤ := a.1*b.2-a.2*b.1
  have e1 : t*A = r*C := by
    dsimp [A,C]
    linear_combination b.1*hy - b.2*hx
  have e2 : t*B = s*C := by
    dsimp [B,C]
    linear_combination a.2*hx - a.1*hy
  have e3 : s*A = r*B := by
    have he : t*(s*A-r*B) = 0 := by
      calc
        _ = s*(t*A-r*C)-r*(t*B-s*C) := by ring
        _ = 0 := by rw [e1,e2]; ring
    have h0 : s*A-r*B = 0 := (mul_eq_zero.mp he).resolve_left (ne_of_gt ht)
    linarith
  have ea : t*|A| = r*|C| := by
    have h := congrArg abs e1
    simpa [abs_mul, abs_of_pos ht, abs_of_pos hr] using h
  have eb : t*|B| = s*|C| := by
    have h := congrArg abs e2
    simpa [abs_mul, abs_of_pos ht, abs_of_pos hs] using h
  have ec : s*|A| = r*|B| := by
    have h := congrArg abs e3
    simpa [abs_mul, abs_of_pos hs, abs_of_pos hr] using h
  let u : Fin 3 → ℤ := ![r,s,t]
  let y : Fin 3 → ℤ := ![|A|,|B|,|C|]
  have hu : ∀ i, 0 ≤ u i := by
    intro i; fin_cases i <;> simp [u] <;> omega
  have hn : u ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [u] at h0
    omega
  have hy0 : ∀ i, 0 ≤ y i := by
    intro i; fin_cases i <;> simp [y]
  have hp : ∀ i j, u i*y j = u j*y i := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [u,y] <;> nlinarith [ea,eb,ec]
  have hpr : ∀ n : ℕ, (∀ i, (n:ℤ) ∣ u i) → n ∣ 1 := by
    intro n h
    apply hprim n
    · simpa [u] using h 0
    · simpa [u] using h 1
    · simpa [u] using h 2
  obtain ⟨k,hk⟩ := primitive_proportional_integer_multiple u y hu hn hy0 hp hpr
  have hk0 : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    have h2 := hk 2
    simp [u,y,hz,C] at h2
    exact hind h2
  refine ⟨k,hk0,?_,?_,?_⟩
  · simpa [u,y,A] using hk 0
  · simpa [u,y,B] using hk 1
  · simpa [u,y,C] using hk 2
