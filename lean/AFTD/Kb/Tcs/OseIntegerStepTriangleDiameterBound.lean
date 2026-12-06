import AFTD.Prelude
import AFTD.Kb.Tcs.OseIntegralBoundedStepsDivisorObstruction
import AFTD.Kb.Tcs.OseDivisorPowerBound
import AFTD.Kb.Tcs.IsOneStronglyEuclidean
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.C

/-!
# ose_integer_step_triangle_diameter_bound

Topic: algorithms   Node: 7344e95f1f72

Provenance: helper lemma. OP-1304, arXiv:2611.08546, sections 2–4. Related integral-point geometry: arXiv:2606.26311. The hypotheses permit a different Euclidean realization for each probe.

For every natural j there is a positive constant C, uniform over all integer-distance metrics with a positive first geodesic step at most M, such that each side D of every nondegenerate triangle of a one-strongly Euclidean piece satisfies D^j ≤ C M^(j+1).
-/

private theorem ose_divisor_near_linear (j : ℕ) :
    ∃ C : ℕ, 0<C ∧ ∀ D M N : ℕ, 0<D → 0<N → N ≤ 4*D^4 → D<M*N.divisors.card →
      D^j ≤ C * M^(j+1) := by
  obtain ⟨c,hc,hdiv⟩ := ose_divisor_power_bound (4*(j+1))
  refine ⟨4*c,by positivity,?_⟩
  intro D M N hD hN hbound hsmall
  have hp : D^(4*(j+1)) ≤ M^(4*(j+1))*(c*(4*D^4)) :=
    calc D^(4*(j+1)) ≤ (M*N.divisors.card)^(4*(j+1)) := Nat.pow_le_pow_left hsmall.le _
         _ = _ := mul_pow _ _ _
         _ ≤ _ := Nat.mul_le_mul_left _ ((hdiv _ hN.ne').trans (Nat.mul_le_mul_left _ hbound))
  have hcan : (D^j)^4 * D^4 ≤ (4*c*(M^(j+1))^4)*D^4 :=
    calc _ = D^(4*(j+1)) := by rw [←pow_mul,←pow_add]; congr 1; ring
         _ ≤ _ := hp
         _ = _ := by rw [Nat.mul_comm 4 (j+1),pow_mul]; ring
  have hroot := Nat.le_of_mul_le_mul_right hcan (by positivity)
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc _ ≤ 4*c*(M^(j+1))^4 := hroot
       _ ≤ ((4*c)*M^(j+1))^4 := by
         rw [mul_pow]
         exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)

theorem ose_integer_step_triangle_diameter_bound.{u} (j : ℕ) :
    ∃ C : ℕ, 0<C ∧ ∀ {X : Type u} [MetricSpace X] (U : Set X), IsOneStronglyEuclidean U →
      (∀ x y : X, ∃ n : ℕ, dist x y = n) → ∀ (M : ℕ), 0<M →
      (∀ a b : X, a ≠ b → ∃ x, 0<dist a x ∧ dist a x≤M ∧ dist a b=dist a x+dist x b) →
      ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, dist a b < dist c a+dist c b →
        dist c a < dist c b+dist a b → dist c b < dist c a+dist a b →
        (dist a b)^j ≤ (C:ℝ)*(M:ℝ)^(j+1) := by
  obtain ⟨C,hC,hnum⟩ := ose_divisor_near_linear j
  refine ⟨C,hC,?_⟩
  intro X _ U hU hint M hm hstep a ha b hb c hc hd hu hv
  obtain ⟨A,hA⟩ := hint c a
  obtain ⟨B,hB⟩ := hint c b
  obtain ⟨D,hD⟩ := hint a b
  have bound (x y z : X) (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) (p q d : ℕ)
      (h₁ : dist z x=p) (h₂ : dist z y=q) (h₃ : dist x y=d)
      (ht₁ : d<p+q) (ht₂ : q<p+d) (ht₃ : p<q+d) (hle : p≤d) :
      d^j ≤ C*M^(j+1) := by
    obtain ⟨N,hN,hmax,hgrid⟩ := ose_integral_bounded_steps_divisor_obstruction U hU hint M hm
      hstep x y z hx hy hz p q d h₁ h₂ h₃ ht₁ ht₂ ht₃
    apply hnum d M N (by omega) hN _ hgrid
    calc N ≤ 4*d^2*p^2 := hmax
         _ ≤ 4*d^2*d^2 := by gcongr
         _ = _ := by ring
  rw [hA,hB,hD] at hd hu hv
  have td : D<A+B := by exact_mod_cast hd
  have ta : A<B+D := by exact_mod_cast hu
  have tb : B<A+D := by exact_mod_cast hv
  rw [hD]
  suffices s : D^j ≤ C*M^(j+1) by exact_mod_cast s
  by_cases hle : A≤D
  · exact bound a b c ha hb hc _ _ _ hA hB hD td tb ta hle
  · have conj := bound a c b ha hc hb D B A
      (by rw [dist_comm]; exact hD) (by rw [dist_comm]; exact hB)
      (by rw [dist_comm]; exact hA) (by omega) (by omega) (by omega) (by omega)
    exact (Nat.pow_le_pow_left (by omega : D≤A) j).trans conj
