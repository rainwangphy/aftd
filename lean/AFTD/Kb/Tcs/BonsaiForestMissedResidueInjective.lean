import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiPrimeForestInjective
import AFTD.Kb.Tcs.BonsaiForestRow
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder

/-!
# bonsai_forest_missed_residue_injective

Topic: combinatorics   Node: a10a66a8466a

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiments 69735 and 69775. A modular specialization of bonsai_prime_forest_injective.

Let p be a prime. Two induced forests of equal order are isomorphic if for every sample size the difference of their unweighted sample polynomials in the missed count is divisible by X^p−1. This retains the distributions of the missed counts modulo p.
-/

open Polynomial in
theorem bonsai_forest_missed_residue_injective (p : ℕ) (hp : p.Prime)
    {n : ℕ} {A B : Fin n → Fin n → Prop} (ha : is_bonsai_ancestor_order A)
    (hb : is_bonsai_ancestor_order B) {U V : Finset (Fin n)} (size : U.card = V.card)
    (eq : ∀ m, m ≤ U.card →
      X^p-1 ∣ bonsai_forest_row A U m - bonsai_forest_row B V m) :
    ∃ f : Fin n → Fin n, Set.BijOn f (↑U) (↑V) ∧
      ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y) := by
  let : Fact p.Prime := ⟨hp⟩
  let K := CyclotomicField p ℚ
  have cy (F : Type) [Field F] [CharZero F] :
      IsCyclotomicExtension {p} F (CyclotomicField p F) := inferInstance
  have : IsCyclotomicExtension {p} ℚ K := by
    convert! cy ℚ using 1
  have hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  have pw : hζ.toInteger ^ p = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  apply bonsai_prime_forest_injective hζ.toInteger hζ.zeta_sub_one_prime' ha hb size
  intro m hm
  let φ := eval₂RingHom (Int.castRingHom _) hζ.toInteger
  change φ _ = φ _
  obtain ⟨Q,hQ⟩ := eq m hm
  apply sub_eq_zero.mp
  rw [←map_sub,hQ,map_mul,map_sub,map_pow,map_one]
  have e : φ X = hζ.toInteger := by simp [φ]
  rw [e,pw,sub_self,zero_mul]
